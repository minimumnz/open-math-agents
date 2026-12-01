"""Enumerate regular eighteen-vertex extensions above dense fifteen-vertex cores."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import gzip
import json
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent / 'FiniteEnumeration'))
sys.path.insert(0,str(here.parent / 'SeventeenDense'))
from enumerate import extensions, isomorphic, profiles, valid
from joint_extension import Formula
from kostochka_links import parent


def degree(n, family):
    counts = Counter(v for t in family for v in t)
    return [counts[v] for v in range(n)]


def first_stage(rows, solver, core_size):
    buckets = defaultdict(list)
    tested = raw = 0
    for row in rows:
        base = frozenset(map(tuple,row))
        if len(base) != 335 or 335-min(degree(16,base)) != core_size:
            continue
        tested += 1
        for h in extensions(str(solver),16,base,405):
            raw += 1
            stats = profiles(17,h)
            group = buckets[tuple(sorted(stats[1]))]
            if any(isomorphic(17,h,other,stats,t) for other,t in group):
                continue
            if not valid(17,h):
                raise ValueError('invalid intermediate family')
            group.append((h,stats))
        print('first',tested,raw,sum(map(len,buckets.values())),flush=True)
    return [sorted(h) for group in buckets.values() for h,_ in group]


def regular_extensions(base, solver):
    sat = Formula()
    edge = {p:sat.fresh() for p in combinations(range(17),2)}
    for t in sorted(base):
        sat.clauses.append([-edge[p] for p in combinations(t,2)])
    for v,d in enumerate(degree(17,base)):
        sat.exact([x for p,x in edge.items() if v in p],81-d)
    while True:
        result = subprocess.run([solver,'-q','--check','--lrat','--checkproof=2'],
                                input=sat.dimacs(),text=True,capture_output=True)
        if result.returncode == 20 and 's UNSATISFIABLE' in result.stdout:
            return
        if result.returncode != 10 or 's SATISFIABLE' not in result.stdout:
            raise RuntimeError((result.returncode,result.stderr))
        model = {int(v) for line in result.stdout.splitlines() if line.startswith('v ')
                 for v in line.split()[1:] if int(v)>0}
        link = [p for p,x in edge.items() if x in model]
        h = base | {(*p,17) for p in link}
        if len(h)!=486 or set(degree(18,h))!={81} or not valid(18,h):
            raise ValueError('invalid regular extension')
        sat.clauses.append([-edge[p] for p in link])
        yield h


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('catalogue',type=Path)
    parser.add_argument('links',type=Path)
    parser.add_argument('cadical',type=Path)
    parser.add_argument('intermediates',type=Path)
    parser.add_argument('--core-size', type=int, choices=(274,275), default=275,
                        help='size of the largest fifteen-vertex deletion of the sixteen-vertex input')
    args = parser.parse_args()
    if not args.intermediates.exists():
        with (gzip.open(args.catalogue,'rt') if args.catalogue.suffix == '.gz' else args.catalogue.open()) as f:
            rows = first_stage(json.load(f),args.links.resolve(),args.core_size)
        temp = args.intermediates.with_suffix('.tmp.gz')
        with gzip.open(temp,'wt') as f:
            json.dump(rows,f,separators=(',',':'))
        temp.rename(args.intermediates)
    with gzip.open(args.intermediates,'rt') as f:
        rows = json.load(f)
    models = [parent(6,i) for i in range(16)]
    stats = [profiles(18,h) for h in models]
    found = Counter()
    for idx,row in enumerate(rows):
        for h in regular_extensions(frozenset(map(tuple,row)),str(args.cadical.resolve())):
            st = profiles(18,h)
            ids = [i for i,t in enumerate(stats) if sorted(st[1])==sorted(t[1])
                   and isomorphic(18,h,models[i],st,t)]
            if len(ids)!=1:
                print('unclassified',idx,sorted(h),flush=True)
                raise RuntimeError(ids)
            found[ids[0]] += 1
        print('regular',idx+1,len(rows),sum(found.values()),len(found),flush=True)
    print('mask multiplicities',sorted(found.items()),flush=True)


if __name__=='__main__':
    main()

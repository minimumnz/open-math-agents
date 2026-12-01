"""Exact finite tetrahedron search from four vertices; no input family catalogue."""
import argparse
import json
import subprocess
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def triples(n):
    return combinations(range(n), 3)

def valid(n, family):
    return all(not all(e in family for e in combinations(q, 3)) for q in combinations(range(n), 4))

def cyclic(n):
    def selected(t):
        counts = [sum(i % 3 == c for i in t) for c in range(3)]
        return counts == [1, 1, 1] or any(counts[i] == 2 and counts[(i+1)%3] == 1 for i in range(3))
    return frozenset(t for t in triples(n) if selected(t))

def profiles(n, family):
    codegrees = Counter(p for e in family for p in combinations(e, 2))
    colors = [tuple(sorted(codegrees[tuple(sorted((i,j)))] for j in range(n) if i != j))
              for i in range(n)]
    return codegrees,colors

def isomorphic(n, left, right, stats_left, stats_right):
    a, colors = stats_left
    b, target = stats_right
    order = sorted(range(n), key=lambda i: colors.count(colors[i]))
    mapping = {}
    def extend():
        if len(mapping) == n:
            # Explicitly check every accepted permutation before merging two cases.
            image = {tuple(sorted(mapping[i] for i in e)) for e in left}
            require(image == right and len(set(mapping.values())) == n, 'invalid permutation')
            return True
        i = order[len(mapping)]
        for j in range(n):
            if j in mapping.values() or colors[i] != target[j]:
                continue
            if any(a[tuple(sorted((i,u)))] != b[tuple(sorted((j,v)))] for u,v in mapping.items()):
                continue
            if any((tuple(sorted((i,u,v))) in left) !=
                   (tuple(sorted((j,mapping[u],mapping[v]))) in right) for u,v in combinations(mapping,2)):
                continue
            mapping[i] = j
            if extend():
                return True
            del mapping[i]
        return False
    return extend()

def extensions(solver, n, family, t):
    pairs = list(combinations(range(n), 2))
    data = f'{n} {len(family)} {t}\n' + ''.join(' '.join(map(str,e))+'\n' for e in sorted(family))
    r = subprocess.run([solver], input=data, text=True, capture_output=True, check=True)
    for line in r.stdout.splitlines():
        missing = set(map(int, line.split()))
        added = {(*p,n) for i,p in enumerate(pairs) if i not in missing}
        h = family | added
        require(len(h)==t and all(0<=i<len(pairs) for i in missing), 'bad returned link')
        yield h

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('solver', type=Path)
    parser.add_argument('--catalogues', type=Path, help='save labelled representatives for independent checking')
    args=parser.parse_args()
    if args.catalogues: args.catalogues.mkdir(exist_ok=True,parents=True)
    # Candidate values are checked inductively: an upper bound at n requires
    # ruling out candidate[n]+1, since extra triples can always be removed.
    claimed={n:len(cyclic(n)) for n in range(4,16)}
    start={14:claimed[14]+1}
    for n in range(14,4,-1):
        start[n-1]=(start[n]*(n-3)+n-1)//n
    catalogue={}
    solver=str(args.solver.resolve())
    for n in range(4,15):
        require(valid(n,cyclic(n)), 'invalid lower witness')
        for t in range(start[n],claimed[n]+2):
            if n==4:
                cases=[frozenset(h) for h in combinations(triples(4),t) if valid(4,set(h))]
            else:
                floor=(t*(n-3)+n-1)//n
                require(floor>=start[n-1], 'uncovered parent size')
                cases=(h for m in range(floor,claimed[n-1]+1) for base in catalogue[n-1,m]
                       for h in extensions(solver,n-1,base,t))
            seen=defaultdict(list)
            raw=0
            for h in cases:
                raw+=1
                stats=profiles(n,h)
                key=tuple(sorted(stats[1]))
                bucket=seen[key]
                if any(isomorphic(n,h,rep,stats,old) for rep,old in bucket):
                    continue
                require(valid(n,h), 'invalid representative')
                bucket.append((h,stats))
            reps=[rep for bucket in seen.values() for rep,_ in bucket]
            print(n,t,raw,len(reps),flush=True)
            if args.catalogues:
                (args.catalogues/f'{n}-{t}.json').write_text(json.dumps([sorted(h) for h in reps],separators=(',',':')))
            if t==claimed[n]+1:
                require(not reps, f'counterexample at {n} vertices; inspect the saved families')
            catalogue[n,t]=reps
    require(valid(15,cyclic(15)), 'invalid 15-vertex witness')
    upper=15*claimed[14]//12
    require(upper==claimed[15], '15-vertex interval did not close')
    print('15 vertices: deletion upper bound and explicit lower witness both',upper)
if __name__=='__main__':
    main()

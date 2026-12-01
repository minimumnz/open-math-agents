"""Search unrestricted one-vertex extensions of Frohmader's balanced row construction."""
import argparse
from itertools import combinations
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'SeventeenDense'))
from joint_extension import Formula


def parent(k, mask):
    # Row numbers increase with height. The top and irrelevant bottom are red.
    def blue(v):
        row = v // 3
        return 0 < row < k-1 and bool(mask & (1 << (row-1)))

    def allowed(triple):
        a,b,c = triple
        if a%3 == b%3 == c%3:
            return blue(b) != blue(c)
        if len({a%3,b%3,c%3}) == 3:
            return True
        lo,hi = next((x,y) for x,y in combinations(triple,2) if x%3 == y%3)
        single = next(v for v in triple if v not in (lo,hi))
        right = single%3 == (hi+1)%3
        if blue(hi) != right:
            return False
        if single > hi and blue(single) != blue(hi):
            return False
        return True

    vertices = range(3*k)
    edges = {t for t in combinations(vertices,3) if allowed(t)}
    if len(edges) != k*k*(5*k-3)//2:
        raise ValueError((k,mask,'wrong parent size',len(edges)))
    if any(all(t in edges for t in combinations(q,3)) for q in combinations(vertices,4)):
        raise ValueError((k,mask,'invalid parent'))
    link = {p for p in combinations(vertices,2) if allowed((*p,3*k))}
    if len(link) != (5*k*k-k)//2 or any(all(p in link for p in combinations(t,2)) for t in edges):
        raise ValueError((k,mask,'invalid matching lower witness'))
    return edges


def check(k, mask, solver, improvement, smaller=None):
    base = parent(k,mask)
    sat = Formula()
    pairs = {p:sat.fresh() for p in combinations(range(3*k),2)}
    for t in sorted(base):
        sat.clauses.append([-pairs[p] for p in combinations(t,2)])
    target = (5*k*k-k)//2 + improvement
    sat.at_least(list(pairs.values()),target)
    if smaller is not None:
        from partition_cuts import certified_partitions, add_cuts
        models,upper = smaller
        partitions = certified_partitions(k,base,models)
        add_cuts(sat,pairs,partitions,k,target,upper)

    # A lexicographically maximal solution in an automorphism orbit satisfies
    # each comparison. This orders copies without excluding the whole orbit.
    def compare(perm):
        rename = lambda t: tuple(sorted(perm[x] for x in t))
        if {rename(t) for t in base} != base:
            return
        previous = []
        for p,a in pairs.items():
            b = pairs[rename(p)]
            if a == b:
                continue
            sat.clauses.append(previous + [a,-b])
            prefix = sat.fresh()
            sat.clauses.append(previous + [-a,-b,prefix])
            sat.clauses.append(previous + [a,b,prefix])
            previous = [-prefix]

    vertices = range(3*k)
    compare([v//3*3 + (v+1)%3 for v in vertices])
    for u,v in combinations(vertices,2):
        if u%3 == v%3:
            perm = list(vertices)
            perm[u],perm[v] = v,u
            compare(perm)
    result = subprocess.run([solver,'-q','--check','--lrat','--checkproof=2'],
                            input=sat.dimacs(),text=True,capture_output=True)
    if result.returncode == 20 and 's UNSATISFIABLE' in result.stdout:
        return 'UNSAT'
    if result.returncode != 10 or 's SATISFIABLE' not in result.stdout:
        raise RuntimeError((result.returncode,result.stderr))
    model = {int(x) for line in result.stdout.splitlines() if line.startswith('v ')
             for x in line.split()[1:] if int(x)>0}
    link = {p for p,i in pairs.items() if i in model}
    if len(link)<target or any(all(p in link for p in combinations(t,2)) for t in base):
        raise ValueError('invalid satisfying assignment')
    return sorted(link)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k',type=int)
    parser.add_argument('solver')
    parser.add_argument('--masks',type=int,nargs='+')
    parser.add_argument('--improvement',type=int,default=1)
    parser.add_argument('--partition-cuts',action='store_true',
                        help='verify all smaller masks and use their bounds on disjoint deletions')
    args=parser.parse_args()
    smaller=None
    if args.partition_cuts:
        j=args.k-1
        if j<2:
            parser.error('partition cuts require k at least 3')
        models=[]
        for i in range(1 << (j-2)):
            if check(j,i,args.solver,1)!='UNSAT':
                raise ValueError(('smaller bound failed',j,i))
            models.append(parent(j,i))
        smaller=models,(5*j*j-j)//2
    for mask in args.masks if args.masks is not None else range(1 << (args.k-2)):
        print(args.k,mask,check(args.k,mask,args.solver,args.improvement,smaller),flush=True)

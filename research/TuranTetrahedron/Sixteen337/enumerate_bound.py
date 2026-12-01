"""Extend the prior catalogue to test all sixteen-vertex systems with 337 triples."""
import argparse
from collections import defaultdict,Counter
from itertools import chain
import json
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'FiniteEnumeration'))
from enumerate import cyclic,extensions,isomorphic,profiles,require,valid

def run(solver,prior,output,reference,dense):
    output.mkdir(parents=True,exist_ok=True)
    counts={}
    steps=[(13,173),(14,220),(15,274),(15,275),(16,337)]
    if dense:
        steps.append((16,336))
    for n,target in steps:
        groups=defaultdict(list)
        raw=parents=0
        lower=(target*(n-3)+n-1)//n
        if (n,target)==(16,336):
            lower=274
        for m in range(lower,len(cyclic(n-1))+1):
            if (n-1,m) in counts:
                families=counts[n-1,m]
            else:
                rows=json.loads((prior/f'{n-1}-{m}.json').read_text())
                families=[frozenset(map(tuple,row)) for row in rows]
            for base in families:
                parents+=1
                for h in extensions(solver,n-1,base,target):
                    if reference:
                        deg=Counter(chain.from_iterable(h))
                        if min(deg[v] for v in range(n)) < target-m:
                            continue
                    raw+=1
                    stats=profiles(n,h)
                    group=groups[tuple(sorted(stats[1]))]
                    if any(isomorphic(n,h,g,stats,q) for g,q in group):
                        continue
                    require(valid(n,h),'invalid representative')
                    group.append((h,stats))
        reps=[g for group in groups.values() for g,_ in group]
        print(n,target,parents,raw,len(reps),flush=True)
        counts[n,target]=reps
        suffix='-dense' if (n,target)==(16,336) else ''
        (output/f'{n}-{target}{suffix}.json').write_text(json.dumps([sorted(g) for g in reps],separators=(',',':')))
    require(not counts[16,337],'found a 337-edge family')
    if dense:
        require(not counts[16,336],'found a nonregular 336-edge family')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('solver',type=Path)
    p.add_argument('prior',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--reference',action='store_true')
    p.add_argument('--dense-336',action='store_true',help='test whether any 336-edge family has a deletion above 273 edges')
    a=p.parse_args()
    run(str(a.solver.resolve()),a.prior,a.output,a.reference,a.dense_336)

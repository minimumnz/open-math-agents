"""Construct all fourteen-vertex parent types having 219 edges."""
import argparse
from collections import Counter,defaultdict
from itertools import chain
import json
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'FiniteEnumeration'))
from enumerate import extensions,isomorphic,profiles,require,valid

def run(solver,near,extreme,output,reference,n=14,target=219):
    groups=defaultdict(list)
    total=raw=0
    for path in (near,extreme):
        for row in json.loads(path.read_text()):
            family=frozenset(map(tuple,row))
            total+=1
            for h in extensions(solver,n-1,family,target):
                if reference:
                    deg=Counter(chain.from_iterable(h))
                    if min(deg[i] for i in range(n))<target-len(family):
                        continue
                raw+=1
                stats=profiles(n,h)
                bucket=groups[tuple(sorted(stats[1]))]
                if any(isomorphic(n,h,g,stats,q) for g,q in bucket):
                    continue
                require(valid(n,h),'invalid representative')
                bucket.append((h,stats))
    reps=[sorted(h) for bucket in groups.values() for h,q in bucket]
    output.write_text(json.dumps(reps,separators=(',',':')))
    print(n,target,total,raw,len(reps))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('solver',type=Path)
    p.add_argument('near',type=Path)
    p.add_argument('extreme',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--reference',action='store_true')
    p.add_argument('--fifteen',action='store_true',help='extend 219- and 220-edge parents to 273 triples on 15 vertices')
    a=p.parse_args()
    n,target = (15,273) if a.fifteen else (14,219)
    run(str(a.solver.resolve()),a.near,a.extreme,a.output,a.reference,n,target)

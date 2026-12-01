"""Extend both vertices of a pair of maximum codegree in a regular candidate."""
import argparse
import json
import os
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'FiniteEnumeration'))
from enumerate import extensions,require,valid

def run(solver,parent,k):
    rows=json.loads(parent.read_text())
    os.environ['PAIR_BOUND']=str(k)
    middle=0
    for row in rows:
        h=frozenset(map(tuple,row))
        require(len(h)==210+k,'incorrect parent size')
        for child in extensions(solver,14,h,273):
            middle+=1
            for full in extensions(solver,15,child,336):
                require(valid(16,full),'invalid sixteen-vertex family')
                raise RuntimeError(f'found a counterexample: {sorted(full)}')
    print(k,len(rows),middle,0,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('solver',type=Path)
    p.add_argument('catalogue',type=Path)
    p.add_argument('k',type=int,choices=(9,10))
    a=p.parse_args()
    run(str(a.solver.resolve()),a.catalogue,a.k)

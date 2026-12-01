"""Test 338 using the forced chain of deletions 338 -> 275 -> 220 -> 174."""
from pathlib import Path
from collections import defaultdict
import sys, json
d=Path(__file__).resolve().parent
sys.path.insert(0,str(d.parent/'FiniteEnumeration'))
from enumerate import extensions,profiles,isomorphic,valid,require
if len(sys.argv) != 3:
    raise SystemExit('usage: python3 bound.py SOLVER CATALOGUE_13_174')
solver=Path(sys.argv[1]).resolve()
parents=[frozenset(map(tuple,row)) for row in json.loads(Path(sys.argv[2]).read_text())]
for n,t in [(14,220),(15,275),(16,338)]:
    seen=defaultdict(list)
    raw=0
    for parent in parents:
        for child in extensions(str(solver),n-1,parent,t):
            raw+=1
            p=profiles(n,child)
            bucket=seen[tuple(sorted(p[1]))]
            if any(isomorphic(n,child,h,p,q) for h,q in bucket):
                continue
            require(valid(n,child),'invalid child')
            bucket.append((child,p))
    children=[h for group in seen.values() for h,p in group]
    print(n,t,'parents',len(parents),'links',raw,'types',len(children),flush=True)
    parents=children
require(not parents, 'a 338-edge extension exists')

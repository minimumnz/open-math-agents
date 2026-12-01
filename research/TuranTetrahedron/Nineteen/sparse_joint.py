"""Ask whether a given 273-triple core has an 81-regular, codegree-ten completion."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import gzip
import json
import subprocess
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'SeventeenDense'))
from joint_extension import Formula


def check(row,solver):
    base=frozenset(map(tuple,row))
    if len(base)!=273:raise ValueError('wrong parent size')
    sat=Formula()
    vertices=range(18)
    restored=(15,16,17)
    var={t:sat.fresh() for t in combinations(vertices,3) if t[-1]>=15 and t!=restored}
    for q in combinations(vertices,4):
        faces=list(combinations(q,3))
        if all(t in base or t in var for t in faces):
            sat.clauses.append([-var[t] for t in faces if t in var])
    degree=Counter(v for t in base for v in t)
    codegree=Counter(p for t in base for p in combinations(t,2))
    for v in range(15):
        sat.exact([lit for t,lit in var.items() if v in t],81-degree[v])
    for a,b in combinations(vertices,2):
        lits=[lit for t,lit in var.items() if a in t and b in t]
        if a>=15:
            sat.exact(lits,10)
        else:
            sat.at_most(lits,10-codegree[a,b])
    old_pairs=list(combinations(range(15),2))
    for a in restored:
        sat.exact([var[(*p,a)] for p in old_pairs],61)
    # Permuting the three restored vertices can order their old-pair links.
    for a,b in [(15,16),(16,17)]:
        previous=[]
        for p in old_pairs:
            x,y=var[(*p,a)],var[(*p,b)]
            sat.clauses.append(previous+[x,-y])
            prefix=sat.fresh()
            sat.clauses.append(previous+[-x,-y,prefix])
            sat.clauses.append(previous+[x,y,prefix])
            previous=[-prefix]
    run=subprocess.run([solver,'-q','--check','--lrat','--checkproof=2'],input=sat.dimacs(),
                       text=True,capture_output=True)
    if run.returncode==20 and 's UNSATISFIABLE' in run.stdout:return None
    if run.returncode!=10 or 's SATISFIABLE' not in run.stdout:raise RuntimeError(run.stderr)
    model={int(x) for l in run.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
    result=base|{t for t,x in var.items() if x in model}
    if (len(result)!=486 or set(Counter(v for t in result for v in t).values())!={81}
            or max(Counter(p for t in result for p in combinations(t,2)).values())>10
            or any(all(t in result for t in combinations(q,3)) for q in combinations(vertices,4))):
        raise ValueError('invalid witness')
    return sorted(result)


if __name__=='__main__':
    solver,path,start,stop=sys.argv[1:]
    with gzip.open(path,'rt') as f:rows=json.load(f)
    for idx in range(int(start),int(stop)):
        result=check(rows[idx],solver)
        print(idx,'UNSAT' if result is None else json.dumps(result),flush=True)
        if result is not None:break

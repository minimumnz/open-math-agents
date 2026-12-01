"""Independent SAT encoding for extension of each 13-vertex extremal family."""
import argparse
import json
import subprocess
from itertools import combinations
from pathlib import Path

def encode(family):
    pairs={p:i+1 for i,p in enumerate(combinations(range(13),2))}
    clauses=[tuple(pairs[p] for p in combinations(t,2)) for t in family]
    count=len(pairs); previous={}
    # Positive variable = omitted link pair. An added vertex needs 47
    # incident triples, so at most 78-47=31 variables may be true.
    for i in range(1,79):
        row={}
        for j in range(1,min(i,32)+1):
            count+=1;row[j]=count
            if j in previous:clauses.append((-previous[j],count))
            if j==1:clauses.append((-i,count))
            else:clauses.append((-i,-previous[j-1],count))
        previous=row
    clauses.append((-previous[32],))
    return f'p cnf {count} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)

def run():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('solver',type=Path);p.add_argument('catalogue',type=Path)
    p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int)
    args=p.parse_args();families=json.loads(args.catalogue.read_text())
    for i in range(args.start,len(families) if args.stop is None else args.stop):
        family=families[i]
        if len(family)!=174 or len(set(map(tuple,family)))!=174:raise ValueError('wrong parent family')
        r=subprocess.run([args.solver,'-q','--check','--checkproof=2','--lrat'],input=encode(family),text=True,capture_output=True)
        if r.returncode!=20 or 's UNSATISFIABLE' not in r.stdout:
            raise RuntimeError(f'{i}: solver exit {r.returncode}: {r.stdout} {r.stderr}')
        print(i,'UNSAT',flush=True)
if __name__=='__main__':run()

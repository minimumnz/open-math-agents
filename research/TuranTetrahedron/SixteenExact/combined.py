"""Count both stages in one solver process per fourteen-vertex parent."""
import argparse
from pathlib import Path
import json
import subprocess

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('solver',type=Path)
    parser.add_argument('catalogue',type=Path)
    parser.add_argument('k',type=int,choices=(9,10))
    args=parser.parse_args()
    rows=json.loads(args.catalogue.read_text())
    total=0
    for i,row in enumerate(rows):
        data=f'{args.k} {len(row)}\n'+''.join(' '.join(map(str,t))+'\n' for t in row)
        result=subprocess.run([str(args.solver.resolve())],input=data,text=True,capture_output=True,check=True)
        middle,full=map(int,result.stdout.split())
        if full:raise RuntimeError(f'{full} sixteen-vertex solutions at parent {i}')
        total+=middle
    print(args.k,len(rows),total,0)
if __name__=='__main__':
    main()

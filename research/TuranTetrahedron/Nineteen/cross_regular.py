"""Compare actual labelled extensions from two independent terminal solvers."""
import gzip
import json
from pathlib import Path
import subprocess
import sys
from dense_regular import regular_extensions


def row_links(solver,base):
    data = '405\n' + ''.join('%d %d %d\n'%e for e in sorted(base))
    result = subprocess.run([solver],input=data,text=True,capture_output=True,check=True)
    links = set()
    for line in result.stdout.splitlines():
        masks = list(map(int,line.split()))
        if len(masks)!=17 or any(m<0 or m>=1<<17 or (m>>v)&1 for v,m in enumerate(masks)):
            raise ValueError('invalid neighbourhood masks')
        if any(((masks[v]>>w)&1)!=((masks[w]>>v)&1) for v in range(17) for w in range(v)):
            raise ValueError('asymmetric neighbourhood masks')
        link = frozenset((v,w) for v in range(17) for w in range(v+1,17) if (masks[v]>>w)&1)
        if link in links:
            raise ValueError('repeated link')
        links.add(link)
    return links


def main(catalogue, rowsolver, sat):
    with gzip.open(catalogue,'rt') as f:
        parents=json.load(f)
    count=0
    positive=0
    for i,row in enumerate(parents):
        base=frozenset(map(tuple,row))
        rows=row_links(rowsolver,base)
        checked={frozenset((a,b) for a,b,c in h if c==17) for h in regular_extensions(base,sat)}
        if rows!=checked:
            raise ValueError((i,len(rows),len(checked)))
        count+=len(rows)
        positive+=bool(rows)
    print(len(parents),positive,count,'identical labelled links')


if __name__=='__main__':
    main(sys.argv[1],str(Path(sys.argv[2]).resolve()),str(Path(sys.argv[3]).resolve()))

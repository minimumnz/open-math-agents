"""Check a catalogue by streaming each retained parent to the neighbourhood solver."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import subprocess
import tempfile

def run():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('solver',type=Path)
    parser.add_argument('catalogue',type=Path)
    parser.add_argument('n',type=int)
    parser.add_argument('edges',type=int)
    parser.add_argument('targets',type=int,nargs='+')
    parser.add_argument('--max-deletion',type=int)
    args=parser.parse_args()
    with (gzip.open(args.catalogue,'rt') if args.catalogue.suffix=='.gz' else args.catalogue.open()) as f:
        rows=json.load(f)
    count=0
    with tempfile.TemporaryFile(mode='w+') as stream:
        for row in rows:
            if len(row)!=args.edges:
                raise ValueError('wrong parent size')
            if args.max_deletion is not None:
                deg=Counter(v for t in row for v in t)
                if args.edges-min(deg[i] for i in range(args.n))!=args.max_deletion:
                    continue
            stream.writelines('%d %d %d\n'%tuple(t) for t in row)
            count+=1
        stream.seek(0)
        proc=subprocess.Popen([str(args.solver.resolve()),*map(str,[args.n,args.edges,*args.targets])],
                              stdin=stream,stdout=subprocess.PIPE,text=True)
        checked=first=second=0
        for checked,line in enumerate(proc.stdout,1):
            a,b=map(int,line.split())
            first+=a;second+=b
            if checked%500==0:
                print(checked,first,second,flush=True)
        if proc.wait()!=0 or checked!=count:
            raise RuntimeError((proc.returncode,checked,count))
        print('done',checked,first,second,flush=True)

if __name__=='__main__':
    run()

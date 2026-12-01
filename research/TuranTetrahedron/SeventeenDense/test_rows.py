"""Compare the row solver with direct small link subsets, including positive cases."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import subprocess
import sys


def children(n,base):
    pairs=list(combinations(range(n),2))
    for size in range(len(pairs)+1):
        # A minimum-degree vertex cannot exceed the average degree.
        if (n-2)*size>3*len(base):
            continue
        for edges in combinations(pairs,size):
            link=set(edges)
            if any(all(p in link for p in combinations(t,2)) for t in base):
                continue
            child=base|{(*p,n) for p in link}
            if all(sum(v in t for t in child)>=size for v in range(n)):
                yield child


def main(solver):
    n=4
    triples=list(combinations(range(n),3))
    count=positive=0
    for m in [1,2,3]:
        base=frozenset(triples[:m])
        data=''.join('%d %d %d\n'%t for t in sorted(base))
        first=Counter()
        second=Counter()
        for mid in children(n,base):
            first[len(mid)]+=1
            for end in children(n+1,mid):
                second[len(mid),len(end)]+=1
        for k in range(m,11):
            for u in range(k,21):
                out=subprocess.check_output([solver,str(n),str(m),str(k),str(u)],input=data,text=True)
                got=tuple(map(int,out.split()))
                if got!=(first[k],second[k,u]):
                    raise ValueError((m,k,u,got,first[k],second[k,u]))
                count+=1
                positive+=bool(second[k,u])
    print(count,'target pairs checked,',positive,'with witnesses')

if __name__=='__main__':
    main(str(Path(sys.argv[1]).resolve()))

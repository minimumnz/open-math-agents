"""Direct check of all pairs of labelled templates for small k."""
from argparse import ArgumentParser
from itertools import combinations, combinations_with_replacement

def check(k):
    pairs=list(combinations(range(3*k),2))
    table=set()
    for rotation in range(3):
        for aset in range(1<<k):
            for bset in range(1<<k):
                mask=0
                for i,(x,y) in enumerate(pairs):
                    (a,u),(b,v)=sorted((((x//k-rotation)%3,x%k),((y//k-rotation)%3,y%k)))
                    if (a,b)==(0,0): take=not (aset>>u & aset>>v & 1)
                    elif (a,b)==(1,1): take=not (bset>>u & bset>>v & 1)
                    elif (a,b)==(0,1): take=not (aset>>u & 1) and (bset>>v & 1)
                    elif (a,b)==(0,2): take=aset>>u & 1
                    else: take=(a,b)==(1,2)
                    if take:mask|=1<<i
                table.add(mask)
    subsets=[]
    for vertices in sorted(range(1<<(3*k)),key=int.bit_count,reverse=True):
        inside=sum(1<<i for i,(x,y) in enumerate(pairs) if vertices>>x & vertices>>y & 1)
        subsets.append((inside,vertices.bit_count()))
    best=0;tested=0
    for x,y in combinations_with_replacement(table,2):
        common=x&y
        alpha=next(size for inside,size in subsets if not inside&common)
        best=max(best,x.bit_count()+y.bit_count()+alpha);tested+=1
    expected=2*(2*k*k+k*(k-1)//2)+2*k
    if best!=expected:raise ValueError((k,best,expected))
    return len(table),tested,best

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('k',type=int,choices=(1,2,3))
    k=parser.parse_args().k
    print(k,*check(k))

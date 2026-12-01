"""Exact maximum link size for a cyclic core with three nonempty color classes."""
import argparse
from itertools import product
from patterns import reduced

def choices(size):
    for major in range(1,size+1):
        for alternate in range(min(major,size-major)+1):
            singles=size-major-alternate
            inside=(size*size-major*major-alternate*alternate-singles)//2
            yield (major,alternate,singles,inside)

def maximum(a,b,c):
    if min(a,b,c)<1:
        raise ValueError('expected three positive sizes')
    # Arrows run opposite to the order of the successor in the triple rule.
    classes=(a,c,b)
    best=0
    for rows in product(*(choices(size) for size in classes)):
        internal=sum(row[3] for row in rows)
        for pattern in reduced:
            for rotation in range(3):
                edges=internal
                for i,(major,alternate,singles,_) in enumerate(rows):
                    target=rows[(i+1)%3]
                    j,l=pattern[(i+rotation)%3]
                    edges+=singles*target[0]
                    if j>=0:edges+=major*target[j]
                    if l>=0:edges+=alternate*target[l]
                best=max(best,edges)
    return best

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sizes',type=int,nargs=3,metavar='SIZE')
    print(maximum(*p.parse_args().sizes))

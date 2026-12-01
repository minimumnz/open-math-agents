"""Construct distinct extensions of one balanced cyclic core with the sharp link size."""
from collections import Counter
from itertools import combinations
import argparse

def core_edge(e,k):
    # The class order here follows the arrows of the link pattern, so an
    # old triple with two in class j has its singleton in class j-1.
    counts=Counter(x//k for x in e)
    return len(counts)==3 or any(counts[j]==2 and counts[(j-1)%3]==1 for j in range(3))

def link(k,a,b):
    result=set()
    for x,y in combinations(range(3*k),2):
        i,j=x//k,y//k
        if i==j:
            selected=(i==0 and y%k>=a) or (i==1 and y%k>=b)
        elif (i,j)==(0,1):
            selected=x%k>=a and y%k<b
        elif (i,j)==(1,2):
            selected=True
        else:
            selected=x%k<a
        if selected:result.add((x,y))
    return result

def cases(k):
    # The standard link has two full cross-pairs and one internal clique.
    standard={(x,y) for x,y in combinations(range(3*k),2)
              if (x//k,y//k) in [(0,1),(1,2),(0,0)]}
    yield 'cyclic',standard
    for a in range(1,k):
        yield f'a={a}, b={k-a}',link(k,a,k-a)
    for a in range(1,k//2+1):
        yield f'a={a}, b={k+1-a}',link(k,a,k+1-a)

def verify(k):
    core=[t for t in combinations(range(3*k),3) if core_edge(t,k)]
    degree_lists=set()
    for name,edges in cases(k):
        if len(edges)!=2*k*k+k*(k-1)//2:raise ValueError((name,"wrong size"))
        if any(all(p in edges for p in combinations(t,2)) for t in core):
            raise ValueError((name,"forbidden triangle"))
        degrees=Counter(v for e in edges for v in e)
        signature=tuple(sorted(degrees[v] for v in range(3*k)))
        if signature in degree_lists:raise ValueError((name,"repeated degree list"))
        degree_lists.add(signature)
    if len(degree_lists)!=k+k//2:raise ValueError("incorrect number of degree lists")
    return len(degree_lists)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('k',type=int)
    k=p.parse_args().k
    if k<1:raise ValueError('k must be positive')
    print(verify(k),'distinct degree lists')

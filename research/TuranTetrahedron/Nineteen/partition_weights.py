"""Sum the certified partition inequality over every eligible triple partition."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from kostochka_links import parent


def weights(base):
    n=18
    full=(1<<n)-1
    degree=Counter(v for t in base for v in t)
    codegree=Counter(p for t in base for p in combinations(t,2))
    eligible=[]
    for t in combinations(range(n),3):
        remaining=len(base)-sum(degree[i] for i in t)+sum(codegree[p] for p in combinations(t,2))-(t in base)
        if remaining==275:
            eligible.append((t,sum(1<<i for i in t)))
    by_first=[[m for t,m in eligible if v in t] for v in range(n)]

    @lru_cache(None)
    def count(mask):
        if mask==0:
            return 1
        v=(mask&-mask).bit_length()-1
        return sum(count(mask^t) for t in by_first[v] if mask&t==t)

    coverage={p:0 for p in combinations(range(n),2)}
    for t,m in eligible:
        ways=count(full^m)
        for p in combinations(t,2):
            coverage[p]+=ways
    partitions=count(full)
    assert sum(coverage.values())==18*partitions
    return partitions,coverage


if __name__=='__main__':
    for mask in range(16):
        num,c=weights(parent(6,mask))
        sorted_weights=sorted(c.values())
        gaps=[sum(sorted_weights[:e])-(360-4*e)*num for e in (88,89,90)]
        print(mask,num,*gaps,flush=True)

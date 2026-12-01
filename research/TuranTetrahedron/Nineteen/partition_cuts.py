"""Use disjoint deletions isomorphic to certified smaller cores to restrict a link."""
from itertools import combinations
from pathlib import Path
from random import Random
import sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'FiniteEnumeration'))
from enumerate import profiles,isomorphic


def certified_partitions(k, base, models, limit=96):
    n=3*k
    vertices=list(range(n))
    smaller=n-3
    known=[profiles(smaller,h) for h in models]
    valid=[]
    for deleted in combinations(vertices,3):
        blocked=set(deleted)
        remaining=[v for v in vertices if v not in blocked]
        renumber=dict(zip(remaining,range(smaller)))
        row=frozenset(tuple(renumber[x] for x in e) for e in base if blocked.isdisjoint(e))
        if len(row)!=len(models[0]):
            continue
        stats=profiles(smaller,row)
        if any(sorted(t[1])==sorted(stats[1]) and isomorphic(smaller,row,h,stats,t)
               for h,t in zip(models,known)):
            valid.append(deleted)
    rand=Random(164)
    result=set()
    for _ in range(limit*80):
        used=set()
        partition=[]
        rand.shuffle(valid)
        for t in valid:
            if used.isdisjoint(t):
                partition.append(t)
                used.update(t)
        if len(used)==n:
            result.add(tuple(sorted(partition)))
        if len(result)>=limit:
            break
    return sorted(result)


def add_cuts(sat, pairs, partitions, k, target, upper):
    # A link edge survives k-2 deletions, plus one when its endpoints
    # lie in the same block. Summing the k certified smaller bounds
    # therefore bounds the number of link edges internal to this partition.
    internal_limit=k*upper-(k-2)*target
    for blocks in partitions:
        internal=[pairs[p] for triple in blocks for p in combinations(triple,2)]
        sat.at_most(internal,internal_limit)

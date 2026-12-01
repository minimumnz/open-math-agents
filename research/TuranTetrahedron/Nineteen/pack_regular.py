"""Find and independently validate disjoint obstructions for a 90-edge link."""
from itertools import combinations
from random import Random
from partition_weights import weights
from kostochka_links import parent


def certificate(mask,attempts=12000):
    base=parent(6,mask)
    partitions,score=weights(base)
    pairs={p for p,w in score.items() if w==0}
    target=max(0,len(pairs)-89)
    index={p:i for i,p in enumerate(sorted(pairs))}
    ids=[]; bits=[]
    for t in sorted(base):
        ps=list(combinations(t,2))
        if all(p in pairs for p in ps):
            ids.append(t);bits.append(sum(1<<index[p] for p in ps))
    rand=Random(379+mask)
    order=list(range(len(bits)))
    best=[];current=[]
    for iteration in range(attempts):
        if len(best)>=target:
            break
        if iteration%150==0:
            current=[]
        elif current:
            if iteration%13==0:
                current=list(best)
            drop=rand.randint(1,min(len(current),rand.choice([2,4,8,12])))
            current=rand.sample(current,len(current)-drop)
        used=0
        for i in current:
            used|=bits[i]
        rand.shuffle(order)
        for i in order:
            if not bits[i]&used:
                current.append(i)
                used|=bits[i]
        if len(current)>len(best):
            best=list(current)
    selected=[ids[i] for i in best]
    used=set()
    for t in selected:
        assert t in base
        ps=set(combinations(t,2))
        assert ps<=pairs and used.isdisjoint(ps)
        used.update(ps)
    return partitions,len(pairs),selected


def excludes_equality(mask, packed):
    """At equality exactly one pair in each packed triple must be missing."""
    base=parent(6,mask)
    _,coverage=weights(base)
    allowed={p for p,v in coverage.items() if v==0}
    owners={p:(i,1<<j) for i,t in enumerate(packed) for j,p in enumerate(combinations(t,2))}
    if len(owners)!=3*len(packed):
        raise ValueError('overlapping packed triples')
    clauses=[]
    for t in sorted(base):
        ps=list(combinations(t,2))
        if all(p in allowed for p in ps):
            clause={}
            for p in ps:
                if p in owners:
                    i,b=owners[p]
                    clause[i]=clause.get(i,0)|b
            if 7 not in clause.values():
                clauses.append(tuple(clause.items()))

    domains=[7]*len(packed)
    narrowed=0
    while True:
        for clause in clauses:
            if any(domains[i]&~bits==0 for i,bits in clause):
                continue
            possible=[(i,domains[i]&bits) for i,bits in clause if domains[i]&bits]
            if not possible:
                return True,narrowed
            if len(possible)==1:
                i,bits=possible[0]
                domains[i]=bits
                narrowed+=1
                break
        else:
            return False,narrowed


def verify_small_cores(mask):
    from collections import Counter
    from pathlib import Path
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'FiniteEnumeration'))
    from enumerate import profiles,isomorphic
    models=[parent(5,i) for i in range(8)]
    types=[profiles(15,m) for m in models]
    totals=Counter()
    base=parent(6,mask)
    for drop in combinations(range(18),3):
        cut=set(drop)
        smaller=[e for e in base if cut.isdisjoint(e)]
        if len(smaller)!=275:
            continue
        labels={v:i for i,v in enumerate(v for v in range(18) if v not in cut)}
        h=frozenset(tuple(labels[v] for v in e) for e in smaller)
        sig=profiles(15,h)
        found=next((i for i,m in enumerate(models) if sorted(types[i][1])==sorted(sig[1])
                    and isomorphic(15,h,m,sig,types[i])),None)
        if found is None:
            raise ValueError((mask,drop,'unclassified smaller parent'))
        totals[found]+=1
    return sum(totals.values())


if __name__=='__main__':
    for mask in range(16):
        smaller=verify_small_cores(mask)
        num,allowed,packing=certificate(mask)
        bound=allowed-len(packing)
        forced=0
        if bound==90:
            contradiction,forced=excludes_equality(mask,packing)
            if contradiction:
                bound-=1
        if num==0 or bound>=90:
            raise RuntimeError((mask,'inconclusive',bound))
        print(mask,smaller,num,allowed,len(packing),forced,'excludes 90',flush=True)

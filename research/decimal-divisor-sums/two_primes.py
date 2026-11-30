"""All positive integers with at most two distinct prime factors."""
from collections import Counter,defaultdict
from fractions import Fraction
from flint import fmpz
from classify import prefix_bound
from powers import check_pair


def exponent_cutoff(p,bound):
    e,power=0,1
    while power<bound:
        e,power=e+1,power*p
    return e


def survives(steps,mod):
    acc=0
    for t in sorted(steps):
        acc=(acc+steps[t])%mod
        if acc==0:
            return True
    return False


def unit_corner(p,q,h):
    base=5 if p==2 else 2 if 5 in (p,q) else 10
    mod=base**h
    limit=10**h
    jumps=defaultdict(int)
    pp=1
    while pp<limit:
        k=pp
        while k<limit:
            scale=10**(len(str(k))-1)
            coefficient=scale*pow(k,-1,mod)
            jumps[Fraction(1)]+=10*coefficient
            jumps[Fraction(k,scale)]-=9*coefficient
            k*=q
        pp*=p
    return survives(jumps,mod),exponent_cutoff(p,limit),exponent_cutoff(q,limit)


def mixed_corner(h):
    # x=5^j. Multiply S(2^i 5^j) by 2^digits(x) 5^(digits(x)-j).
    # Divisor 2^a 5^(j-u) contributes 2^(a+g) 5^(g-u) modulo 2^h.
    limit=10**h
    K=exponent_cutoff(5,limit)
    mod=2**h
    jumps=defaultdict(int)
    for a in range(K):
        for u in range(K-a):
            k=Fraction(5**u,2**a)
            g=len(str(k.numerator))-len(str(k.denominator))
            scale=Fraction(10)**g
            if scale>k:
                g-=1
                scale/=10
            coefficient=2**(a+g)*pow(5,g-u,mod)
            jumps[Fraction(1)]+=10*coefficient
            jumps[k/scale]-=9*coefficient
    return survives(jumps,mod),K,K


def check(max_h=26):
    hist=Counter()
    hits=set()
    for p in (2,3,5,7):
        h,values=check_pair(1,p,[1],max_h)
        assert h and not values
        threshold=10**h
        E=exponent_cutoff(p,threshold)
        # With q >= threshold, only powers of p can occur among the
        # complementary divisors below threshold. When e>=E the residue
        # certificate for p is unchanged up to the unit q^f.
        B=max([threshold-1]+[prefix_bound(p**e,[p**i for i in range(e+1)]) for e in range(1,E)])
        print('first prime',p,'second prime at most',B,flush=True)
        for q in range(p+1,B+1):
            if not fmpz(q).is_prime():
                continue
            for h in range(1,max_h+1):
                live,A,F=mixed_corner(h) if (p,q)==(2,5) else unit_corner(p,q,h)
                if not live:
                    break
            else:
                raise ValueError(('unresolved corner',p,q))
            hist['corners']+=1
            hist['max corner depth']=max(hist['max corner depth'],h)
            for fixed,free,cutoff in ((p,q,A),(q,p,F)):
                ds=[1]
                for e in range(1,cutoff):
                    ds.append(fixed**e)
                    h,rows=check_pair(ds[-1],free,ds,max_h)
                    if h is None:
                        raise ValueError(('unresolved row',p,q,fixed,e))
                    hits.update(n for _,_,_,n,_ in rows)
                    hist['rows']+=1
                    hist['max row depth']=max(hist['max row depth'],h)
    print('solutions',sorted(hits),dict(hist))


if __name__=='__main__':
    check()

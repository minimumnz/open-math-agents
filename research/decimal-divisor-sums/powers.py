"""Certify entire families m*p^e by their highest decimal places."""
from fractions import Fraction
from collections import defaultdict
from bisect import bisect_right
from math import isqrt
from sys import argv
from flint import fmpz


def divisors(n):
    small = [d for d in range(1, isqrt(n)+1) if n%d == 0]
    return small + [n//d for d in reversed(small) if d*d != n]


def possible(m, p, h, ds):
    """Whether any leading mantissa survives h places once p^e >= 10^h."""
    mod = (5 if p == 2 else 2 if p == 5 else 10)**h
    inv = pow(p, -1, mod)
    jumps = defaultdict(int)
    for d in ds:
        k, coeff = d, m//d
        while k < 10**h:
            # For t in [1,10), the gap in digit lengths associated to k
            # drops at most once, at t=k/10^j. Exact powers drop at 1.
            j = len(str(k))-1
            val = coeff*10**j
            jumps[Fraction(1)] += 10*val
            jumps[Fraction(k,10**j)] -= 9*val
            k *= p
            coeff = coeff*inv % mod
    value = 0
    for t in sorted(jumps):
        value = (value+jumps[t]) % mod
        if value == 0:
            return True
    return False


def check_pair(m,p,ds,max_depth):
    for h in range(1,max_depth+1):
        if possible(m,p,h,ds):
            continue
        hits = []
        vals = list(ds)
        pe = 1
        while pe < 10**h:
            if pe > 1:
                D = 10**len(str(m*pe))
                A = sum(d*(D//10**len(str(d))) for d in vals)
                if A%D == 0:
                    hits.append((m,p,pe,m*pe,A//D))
            pe *= p
            vals.extend(d*pe for d in ds)
        return h,hits
    return None,[]


def run(limit,max_depth):
    counts=defaultdict(int)
    rows = [(m, divisors(m)) for m in range(1,limit+1)]
    maximum = max(10*m*len(ds) for m,ds in rows)
    primes = [p for p in range(2,maximum+1) if fmpz(p).is_prime()]
    for m,ds in rows:
        B=10*m*len(ds)
        for p in primes[:bisect_right(primes,B)]:
            if m%p == 0:
                continue
            h,hits=check_pair(m,p,ds,max_depth)
            counts[h]+=1
            if h is None or hits:
                print(m,p,h,hits,flush=True)
        if m%25 == 0:
            print("completed",m,dict(counts),flush=True)
    print("total",dict(counts),flush=True)


if __name__=='__main__':
    run(int(argv[1]),int(argv[2]))

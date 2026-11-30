"""Independent census using the coarse Lean bound alone; no mantissa pruning."""
from functools import lru_cache
from fractions import Fraction
from sys import argv
from flint import fmpz


@lru_cache(maxsize=16384)
def prime_factors(x):
    return tuple(int(p) for p,_ in fmpz(x).factor())


def divisors(n):
    factors = [(int(p),int(e)) for p,e in fmpz(n).factor()]
    ds = [1]
    for p,e in factors:
        ds = [d*p**i for d in ds for i in range(e+1)]
    return ds


def census(T):
    stack = [(1,1)]
    hits = []
    nodes = 0
    while stack:
        a,last = stack.pop()
        nodes += 1
        ds = divisors(a)
        tau = len(ds)
        budget = T//tau
        D = 10**len(str(a))
        S = sum(Fraction(d,10**len(str(d))) for d in ds)
        if a>1 and S.denominator==1:
            hits.append((a,int(S)))
        if budget<2:
            continue
        B = 10*a*tau
        terminal = {2,5}
        A = int(D*S)
        for z in range(int(S)+1,T):
            terminal.update(prime_factors(z*D-A))
        if budget>=4:
            eligible = {q for q in range(last+1,B+1) if fmpz(q).is_prime()}
        else:
            eligible = terminal
        for q in eligible:
            if q<=last or q>B:
                continue
            for e in range(1,budget):
                if (e+1)*2<=budget or q in terminal:
                    stack.append((a*q**e,q))
    return sorted(hits),nodes


if __name__=='__main__':
    print(census(int(argv[1])),flush=True)

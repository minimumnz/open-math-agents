"""A second census, computing each mantissa interval directly at its right limit."""
from bisect import bisect_right
from functools import lru_cache
from sys import argv
from flint import fmpz

small_primes = tuple(i for i in range(2,8193) if fmpz(i).is_prime())


def scale(x):
    return 10**len(str(x))


@lru_cache(maxsize=8192)
def prime_factors(x):
    return tuple(int(p) for p,_ in fmpz(x).factor())


def limit(a, ds):
    # At t just below u/v, floor(t*d) = (u*d-1)//v.
    # Use twice the necessary precision to avoid adjusting any threshold.
    unit = 100*scale(a)
    best = 5
    for v in ds:
        u = scale(v)
        c = sum(d*(unit//scale((u*d-1)//v)) for d in ds)
        divisor = 1
        while c%10 == 0:
            divisor *= 10
            c //= 10
        best = max(best,(10*a*u*divisor-1)//(unit*v))
    return best


def solve(T):
    hits = []
    stack = [(1, [1], 1)]
    prefixes = 0
    while stack:
        a,ds,previous = stack.pop()
        prefixes += 1
        tau = len(ds)
        budget = T//tau
        B = limit(a,ds)
        if B<=previous:
            continue
        if B<=8192:
            nexts = small_primes[bisect_right(small_primes,previous):bisect_right(small_primes,B)]
        elif budget>=4:
            nexts = (i for i in range(previous+1,B+1) if fmpz(i).is_prime())
        else:
            denom = scale(a)
            numer = sum(d*(denom//scale(d)) for d in ds)
            qs = {2,5}
            for z in range(numer//denom+1,tau*budget):
                qs.update(prime_factors(z*denom-numer))
            nexts = [q for q in qs if previous<q<=B]
        base = scale(a)
        base_num = sum(d*(base//scale(d)) for d in ds)
        for q in nexts:
            numerator,denominator,qe = base_num,base,1
            expanded = ds[:]
            for e in range(1,budget):
                qe *= q
                den = scale(a*qe)
                row = [qe*d for d in ds]
                numerator = numerator*(den//denominator) + sum(d*(den//scale(d)) for d in row)
                denominator = den
                if numerator%den == 0:
                    hits.append((a*qe,numerator//den))
                if 2*(e+1)<=budget:
                    expanded = expanded+row
                    stack.append((a*qe,expanded,q))
    return sorted(hits),prefixes


if __name__=='__main__':
    print(solve(int(argv[1])),flush=True)

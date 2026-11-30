"""Enumerate every integral decimal divisor sum with at most T divisors."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import groupby
from sys import argv
from flint import fmpz


@lru_cache(maxsize=16384)
def factors(x):
    return tuple(int(p) for p, _ in fmpz(x).factor())


def prefix_bound(a, ds):
    # Normalize b = t * 10^h with 1 <= t < 10. The integer C below
    # uses one spare decimal place until a*t gains a digit.
    width = len(str(a)) + 1
    D = 10**width
    changes = sorted((Fraction(10**len(str(d)), d), d * 10**(width-len(str(d))))
                     for d in ds)
    C = sum(v for _, v in changes)
    best = 5
    for t, it in groupby(changes, key=lambda row: row[0]):
        # In [previous threshold, t), divisors having all of b as a
        # factor have common numerator b*C at the scale 10^(h+width).
        z = C
        trailing = 1
        while z % 10 == 0:
            z //= 10
            trailing *= 10
        # q <= (10*a*t/D)*10^v_10(C), with t the next open endpoint.
        best = max(best, (10*a*t.numerator*trailing - 1)//(D*t.denominator))
        C -= sum(9*(v//10) for _,v in it)
    return best


def fraction_sum(ds):
    D = 10**len(str(ds[-1]))
    return sum(d*(D//10**len(str(d))) for d in ds), D


def extend(ds,q,e):
    return sorted(d*q**i for i in range(e+1) for d in ds)


def classify(T):
    hits = []
    counts = Counter()
    def visit(a, ds, prev):
        tau = len(ds)
        counts['prefixes'] += 1
        A,D = fraction_sum(ds)
        budget = T//tau
        bound = prefix_bound(a, ds)
        # If q is the final prime, q divides zD-A unless q divides 10.
        candidates = {2,5}
        for z in range(A//D+1, tau*budget):
            candidates.update(factors(z*D-A))
        for q in sorted(candidates):
            if not prev < q <= bound:
                continue
            for e in range(1,budget):
                vals = extend(ds,q,e)
                num,den = fraction_sum(vals)
                counts['direct_checks'] += 1
                if num % den == 0:
                    hits.append((a*q**e,num//den,len(vals)))
        # If q precedes another prime, leave room in the budget for that factor.
        if budget >= 4:
            for q in range(max(2,prev+1), bound+1):
                if not fmpz(q).is_prime():
                    continue
                for e in range(1,budget//2):
                    visit(a*q**e,extend(ds,q,e),q)
    visit(1,[1],1)
    return sorted(hits),dict(counts)


if __name__=='__main__':
    print(classify(int(argv[1])),flush=True)

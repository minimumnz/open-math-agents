"""Bound the third prime in a putative solution without limiting the later factors."""

from collections import Counter

from flint import fmpz

from classify import prefix_bound
from crosscheck import limit as independent_bound
from powers import check_pair
from two_primes import exponent_cutoff, mixed_corner, unit_corner


def bounds(p, q, rows):
    for H in range(1, 27):
        live, A, B = mixed_corner(H) if (p, q) == (2, 5) else unit_corner(p, q, H)
        if not live:
            break
    else:
        raise ValueError((p, q))
    Q = 10**H - 1
    worst = ("corner", H)
    for fixed, free, cutoff in ((p, q, A), (q, p, B)):
        fixed_ds = [1]
        for e in range(1, cutoff):
            fixed_ds.append(fixed**e)
            h, solutions = check_pair(fixed_ds[-1], free, fixed_ds, 26)
            if h is None or solutions:
                raise ValueError((p, q, e, solutions))
            if 10**h - 1 > Q:
                Q = 10**h - 1
                worst = ("strip", fixed, e, free, h)
            rows["strips"] += 1
            ds = fixed_ds[:]
            for f in range(1, exponent_cutoff(free, 10**h)):
                ds = ds + [d * free**f for d in fixed_ds]
                cap = prefix_bound(fixed**e * free**f, ds)
                if cap != independent_bound(fixed**e * free**f, ds):
                    raise ValueError(("prefix disagreement", fixed, e, free, f))
                if cap > Q:
                    Q = cap
                    worst = ("prefix", fixed, e, free, f)
                rows["prefixes"] += 1
    return Q, worst


def main():
    result = []
    stats = Counter()
    for p, Q in ((2, 99), (3, 9), (5, 9999)):
        for q in range(p + 1, Q + 1):
            if fmpz(q).is_prime():
                limit, why = bounds(p, q, stats)
                result.append((p, q, limit, why))
    print("pairs", len(result), "max", max(result, key=lambda x: x[2]), dict(stats))
    for row in result:
        print(*row, sep="\t")


if __name__ == "__main__":
    main()

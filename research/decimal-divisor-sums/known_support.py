"""Determine every solution on the prime support of 16450, with all exponents free."""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

from powers import check_pair
from three_prime_windows import intervals, normalize, reflected
from three_primes import exact
from two_primes import exponent_cutoff
from verify_ten import verify


@cache
def mixed_windows(ps, es, h):
    data = tuple(zip(ps, es))
    rows = []
    for p in (2, 5):
        a, live = intervals(ps, es, h, True, p)
        if any(live) != reflected(p, h, data):
            raise ValueError(("residue evaluators disagree", p, es, h))
        rows.append((a, live))
    joint = False
    if es[0] > 0 and es[1] > 0:
        # x_5/x_2 = 2^i/5^j, the scaling between the two mantissas.
        z = Fraction(2 ** es[0], 5 ** es[1])
        (a, la), (b, lb) = rows
        joint = all(
            not (
                la[bisect_right(a, t) - 1] and lb[bisect_right(b, normalize(z * t)) - 1]
            )
            for t in set(a) | {normalize(t / z) for t in b}
        )
    return not any(rows[0][1]), not any(rows[1][1]), joint


def visit(ps, ranges, h, found, counts):
    caps = [exponent_cutoff(2 if p in (2, 5) else p, 10**h) for p in ps]
    choices = [
        [a] if a > 0 else [*range(-a, k), -max(k, -a)] for a, k in zip(ranges, caps)
    ]
    for es in product(*choices):
        if min(es) > 0:
            if exact(tuple(zip(ps, es))):
                found.add(prod(p**e for p, e in zip(ps, es)))
            counts["finite"] += 1
            continue
        small = [
            prod(p ** abs(e) for p, e in zip(ps, es) if p != d) >= 10 ** (h - 1)
            for d in (2, 5)
        ]
        a, b, c = mixed_windows(ps, tuple(max(-1, e) for e in es), h)
        if (small[0] and a) or (small[1] and b) or (all(small) and c):
            counts["windows"] += 1
            continue
        if h >= 6 and sum(e < 0 for e in es) == 1:
            free_i = next(i for i, e in enumerate(es) if e < 0)
            free = ps[free_i]
            ds = [1]
            for p, e in zip(ps, es):
                if e > 0:
                    ds = [d * p**j for d in ds for j in range(e + 1)]
            k, ys = check_pair(max(ds), free, ds, 40)
            if k is None:
                raise ValueError(("strip", es))
            verify(max(ds), tuple(sorted(ds)), (free,), k)
            for _, _, power, n, _ in ys:
                if power >= free ** (-es[free_i]):
                    found.add(n)
            counts["strips"] += 1
            continue
        if h >= 16:
            raise ValueError(("unresolved", es, h))
        visit(ps, es, h + 1, found, counts)


if __name__ == "__main__":
    for primes, expected in [((2, 5, 7, 47), {16450}), ((2, 5, 3, 7), set())]:
        hits = set()
        counts = Counter()
        visit(primes, (-1,) * len(primes), 1, hits, counts)
        if hits != expected:
            raise ValueError((primes, hits))
        print(primes, sorted(hits), dict(counts))

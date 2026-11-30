"""Bound a possible next prime when three exponents have become finite."""

from bisect import bisect_right
from functools import cache
from itertools import accumulate, groupby
from math import prod

from classify import prefix_bound
from crosscheck import limit as independent_bound


def grouped_bound(n, divisors):
    """Evaluate each right limit by grouping equal digit lengths and summing subranges."""
    groups = []
    unit = 100 * 10 ** len(str(n))
    for width, group in groupby(sorted(divisors), key=lambda v: len(str(v))):
        vals = list(group)
        groups.append((10**width, vals, list(accumulate(vals, initial=0))))
    best = 5
    for v in divisors:
        u = 10 ** len(str(v))
        c = 0
        for decade, vals, sums in groups:
            # At the open right endpoint u/v, d has its original width exactly
            # when u*d <= decade*v. Equality belongs to this side.
            split = bisect_right(vals, decade * v // u)
            c += (unit // (10 * decade)) * (sums[-1] + 9 * sums[split])
        trailing = 1
        while c % 10 == 0:
            trailing *= 10
            c //= 10
        best = max(best, (10 * n * u * trailing - 1) // (unit * v))
    return best


@cache
def finite_bound(factors):
    n = prod(p**e for p, e in factors)
    coarse = 10 * n * prod(e + 1 for p, e in factors)
    if coarse <= 10**15:
        return coarse
    divisors = [1]
    for p, e in factors:
        divisors = [d * p**j for d in divisors for j in range(e + 1)]
    bound = prefix_bound(n, divisors)
    checker = independent_bound if len(divisors) <= 100 else grouped_bound
    if bound != checker(n, divisors):
        raise ValueError(("prefix disagreement", factors))
    return min(bound, coarse)


@cache
def strip_bound(fixed, free, last):
    return max(
        finite_bound(tuple(sorted((*fixed, (free, e))))) for e in range(last + 1)
    )

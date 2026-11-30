"""Classify all positive exponents by successive exact necessary conditions."""

from collections import Counter
from functools import cache
from itertools import product
from math import prod
from sys import argv

from flint import fmpz

from fourth_prime import finite_bound, strip_bound
from powers import check_pair
from three_prime_bounds import find_depth
from three_prime_windows import compatible, intervals, reflected, upper
from two_primes import exponent_cutoff
from verify_ten import verify


@cache
def exact(factors):
    ds = [1]
    for p, e in factors:
        ds = [d * p**i for d in ds for i in range(e + 1)]
    L = len(str(max(ds)))
    return sum(d * 10 ** (L - len(str(d))) for d in ds) % 10**L == 0


@cache
def certificates(data, h):
    ps, es = zip(*data)
    p = next((p for p in ps if p in (2, 5)), None)
    u = upper(h, data)
    if u != any(intervals(ps, es, h, False)[1]):
        raise ValueError(("ordinary residues disagree", data, h))
    if p is None:
        return not u, False, False
    l = reflected(p, h, data)
    if l != any(intervals(ps, es, h, True)[1]):
        raise ValueError(("reflected residues disagree", data, h))
    if not u or not l:
        return not u, not l, False
    return False, False, not compatible(ps, es, h)


def visit(ps, ranges, h, counts):
    """Positive entries fix an exponent. A negative entry -k means every exponent ≥k."""
    dec = next((p for p in ps if p in (2, 5)), None)
    caps = [exponent_cutoff(min(p, 10 // p) if p == dec else p, 10**h) for p in ps]
    choices = [
        [a] if a > 0 else [*range(-a, k), -max(k, -a)] for a, k in zip(ranges, caps)
    ]
    for es in product(*choices):
        if min(es) > 0:
            upper_bound = finite_bound(tuple(zip(ps, es)))
            counts["fourth prime bound"] = max(
                counts["fourth prime bound"], upper_bound
            )
            if exact(tuple(zip(ps, es))):
                raise ValueError(("integral", ps, es))
            counts["exact"] += 1
            continue
        data = tuple((p, max(-1, e)) for p, e in zip(ps, es) if p == dec or p < 10**h)
        if not data:
            raise ValueError(("unexpected empty prime set", ps))
        ordinary, reflected_ok, joint = certificates(data, h)
        nmin = prod(p ** abs(e) for p, e in zip(ps, es))
        xmin = prod(p ** abs(e) for p, e in zip(ps, es) if p != dec)
        if (ordinary and nmin >= 10 ** (h - 1)) or (
            (joint or reflected_ok) and xmin >= 10 ** (h - 1)
        ):
            counts["fourth prime bound"] = max(counts["fourth prime bound"], 10**h - 1)
            counts["windows"] += 1
            continue
        if h >= 9 and sum(e < 0 for e in es) == 1:
            free = next(p for p, e in zip(ps, es) if e < 0)
            ds = [1]
            for p, e in zip(ps, es):
                if e > 0:
                    ds = [d * p**i for d in ds for i in range(e + 1)]
            k, ys = check_pair(max(ds), free, ds, 40)
            if k is None or ys:
                raise ValueError(("strip", ps, es, k, ys))
            verify(max(ds), tuple(sorted(ds)), (free,), k)
            last = exponent_cutoff(free, 10**k) - 1
            small = strip_bound(
                tuple((p, e) for p, e in zip(ps, es) if e > 0), free, last
            )
            counts["fourth prime bound"] = max(
                counts["fourth prime bound"], 10**k - 1, small
            )
            counts["strips"] += 1
            continue
        if h >= 16:
            raise ValueError(("unresolved", ps, es, h))
        visit(ps, es, h + 1, counts)


def run(first, qs):
    total = Counter()
    for q in qs:
        cap = 999 if (first, q) == (3, 7) else 10 ** find_depth((first, q)) - 1
        counts = Counter()
        for r in range(max(first, q) + 1, cap + 1):
            if {2, 5} <= {first, q, r} or not fmpz(r).is_prime():
                continue
            visit(tuple(sorted((first, q, r))), (-1, -1, -1), 1, counts)
            counts["primes"] += 1
        print(first, q, cap, dict(counts), flush=True)
        total["fourth prime bound"] = max(
            total["fourth prime bound"], counts.pop("fourth prime bound", 0)
        )
        total.update(counts)
    return total


if __name__ == "__main__":
    if len(argv) > 1:
        run(int(argv[1]), list(map(int, argv[2:])))
    else:
        qs = [q for q in range(3, 100) if q != 5 and fmpz(q).is_prime()]
        groups = [run(2, qs), run(5, qs), run(3, [7])]
        bound = max(group.pop("fourth prime bound") for group in groups)
        total = sum(groups, Counter())
        total["fourth prime bound"] = bound
        print("Three-prime supports omitting at least one decimal prime", dict(total))

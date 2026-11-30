"""Test 2^a 5^b q^c for every prime q and all positive exponents."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from sys import argv

from flint import fmpz

from fourth_prime import strip_bound
from powers import check_pair
from third_bound import bounds
from two_primes import exponent_cutoff, survives
from verify_ten import verify


def powers(p, N):
    ans = [1]
    while p * ans[-1] < N:
        ans.append(p * ans[-1])
    return ans


def event(jumps, n, d, v, D):
    jumps[Fraction(1)] += 10 * v
    jumps[Fraction(n, d) / D] -= 9 * v


def mixed(m, ds, q, h):
    limit = 10**h
    mod = 2**h
    jumps = defaultdict(int)
    for d in ds:
        for i, v in enumerate(powers(5, limit // d + 1)):
            if d * v >= limit:
                break
            for z in powers(q, (limit - 1) // (d * v) + 1) if q else (1,):
                if d * v * z >= limit:
                    break
                for a in range(i + 1):
                    u = i - a
                    n = d * z * 5**u
                    den = 2**a
                    g = len(str(n)) - len(str(den))
                    D = Fraction(10) ** g
                    if D * den > n:
                        g -= 1
                        D /= 10
                    w = (m // d) * pow(z, -1, mod) * 2 ** (a + g) * pow(5, g - u, mod)
                    event(jumps, n, den, w, D)
    return survives(jumps, mod)


def units(m, ds, p, q, h):
    mod = (5 if 2 in (p, q) else 2 if 5 in (p, q) else 10) ** h
    limit = 10**h
    jumps = defaultdict(int)
    for d in ds:
        for pp in powers(p, limit):
            if d * pp >= limit:
                break
            for qq in powers(q, (limit - 1) // (d * pp) + 1):
                k = d * pp * qq
                if k >= limit:
                    break
                D = 10 ** (len(str(k)) - 1)
                event(jumps, k, 1, (m // d) * pow(pp * qq, -1, mod) * D, D)
    return survives(jumps, mod)


@lru_cache(maxsize=20000)
def strip(m, free, factors, depth):
    ds = [1]
    for p, e in factors:
        ds = [d * p**j for d in ds for j in range(e + 1)]
    h, hits = check_pair(m, free, ds, depth)
    return h, tuple(t[3] for t in hits)


def classify(q, depth, stats):
    hits = set()
    for H in range(1, depth + 1):
        if not mixed(1, [1], q, H):
            break
    else:
        return hits, ("interior", q)
    verify(1, (1,), (2, 5, q), H)
    stats["fourth prime bound"] = max(stats["fourth prime bound"], 10**H - 1)
    cut = exponent_cutoff(5, 10**H)
    stats["max H interior"] = max(stats["max H interior"], H)
    for fixed, cutoff, p, s in (
        (2, cut, 5, q),
        (5, cut, 2, q),
        (q, exponent_cutoff(q, 10**H), 2, 5),
    ):
        for e in range(1, cutoff):
            m = fixed**e
            ds = [fixed**i for i in range(e + 1)]
            for h in range(1, depth + 1):
                if not (
                    mixed(m, ds, None, h) if (p, s) == (2, 5) else units(m, ds, p, s, h)
                ):
                    break
            else:
                return hits, ("face", q, fixed, e)
            verify(m, tuple(ds), (p, s), h)
            stats["fourth prime bound"] = max(stats["fourth prime bound"], 10**h - 1)
            stats["faces"] += 1
            stats["max H face"] = max(stats["max H face"], h)
            A = exponent_cutoff(5 if (p, s) == (2, 5) else p, 10**h)
            F = exponent_cutoff(s, 10**h)
            for fprime, K, free in ((p, A, s), (s, F, p)):
                for j in range(1, K):
                    d, ys = strip(
                        m * fprime**j,
                        free,
                        tuple(sorted(((fixed, e), (fprime, j)))),
                        depth,
                    )
                    if d is None:
                        return hits, ("line", q, fixed, e, fprime, j, free)
                    divisors = tuple(
                        sorted(
                            fixed**x * fprime**y
                            for x in range(e + 1)
                            for y in range(j + 1)
                        )
                    )
                    verify(m * fprime**j, divisors, (free,), d)
                    hits.update(ys)
                    last = exponent_cutoff(free, 10**d) - 1
                    small = strip_bound(
                        tuple(sorted(((fixed, e), (fprime, j)))), free, last
                    )
                    stats["fourth prime bound"] = max(
                        stats["fourth prime bound"], 10**d - 1, small
                    )
                    stats["lines"] += 1
                    stats["max H line"] = max(stats["max H line"], d)
    return hits, None


if __name__ == "__main__":
    B, _ = bounds(2, 5, Counter())
    print("remaining prime bound", B, flush=True)
    a, b, h = map(int, argv[1:4])
    stats = Counter()
    for q in range(a, min(b, B) + 1):
        if q in (2, 5) or not fmpz(q).is_prime():
            continue
        hs, fail = classify(q, h, stats)
        if hs or fail:
            raise ValueError((q, hs, fail))
        stats["primes"] += 1
    print(dict(stats), flush=True)

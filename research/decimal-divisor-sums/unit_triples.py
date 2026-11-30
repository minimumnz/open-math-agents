"""Exhaust three-prime supports that omit a decimal prime."""

from collections import Counter, defaultdict
from sys import argv

from flint import fmpz

from multiples_of_ten import event, powers, strip
from three_prime_bounds import find_depth
from two_primes import exponent_cutoff, survives
from verify_ten import verify


def obstruction(m, ds, primes, h):
    mod = (5 if 2 in primes else 2 if 5 in primes else 10) ** h
    limit = 10**h
    products = [1]
    for p in primes:
        products = [k * v for k in products for v in powers(p, (limit - 1) // k + 1)]
    changes = defaultdict(int)
    for k in products:
        inv = pow(k, -1, mod)
        for d in ds:
            if d * k >= limit:
                continue
            scale = 10 ** (len(str(d * k)) - 1)
            event(changes, d * k, 1, (m // d) * inv * scale, scale)
    return not survives(changes, mod)


def check(primes, fixed, stats, depth):
    m = 1
    ds = [1]
    for p, e in fixed:
        ds = [d * p**j for d in ds for j in range(e + 1)]
        m *= p**e
    if len(primes) == 1:
        h, hits = strip(m, primes[0], fixed, depth)
        if h is None or hits:
            raise ValueError((primes, fixed, h, hits))
    else:
        h = next(
            (h for h in range(1, depth + 1) if obstruction(m, ds, primes, h)), None
        )
        if h is None:
            raise ValueError((primes, fixed))
    verify(m, tuple(sorted(ds)), primes, h)
    stats[len(primes)] += 1
    if len(primes) == 1:
        return
    for p in primes:
        remaining = tuple(q for q in primes if q != p)
        for e in range(1, exponent_cutoff(p, 10**h)):
            check(remaining, tuple(sorted((*fixed, (p, e)))), stats, depth)


def pair(p, q):
    cap = 999 if (p, q) == (3, 7) else 10 ** find_depth((p, q)) - 1
    stats = Counter()
    for r in range(max(p, q) + 1, cap + 1):
        if {2, 5} <= {p, q, r} or not fmpz(r).is_prime():
            continue
        check((p, q, r), (), stats, 30)
    print(p, q, cap, dict(stats), flush=True)


if __name__ == "__main__":
    if len(argv) > 1:
        for q in map(int, argv[2:]):
            pair(int(argv[1]), q)
    else:
        for p in (2, 5):
            for q in range(3, 100):
                if q != 5 and fmpz(q).is_prime():
                    pair(p, q)
        pair(3, 7)

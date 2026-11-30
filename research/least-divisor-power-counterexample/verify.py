"""Certify the least counterexample to the divisor-power union in OEIS A396596.

Run python3 verify.py with assertions enabled. No external packages or input files.
"""

from itertools import zip_longest
from fractions import Fraction
from functools import lru_cache
from math import comb, isqrt, prod

if not __debug__:
    raise RuntimeError("Verification requires assertions.")
N = 32125373280
PRIMES = tuple(p for p in range(2, 50) if all(p % k for k in range(2, isqrt(p) + 1)))


def canonical_below(bound):
    if bound <= 1:
        return

    def visit(n, i, limit, es):
        yield n, tuple(es)
        for b in range(1, limit + 1):
            n *= PRIMES[i]
            if n >= bound:
                break
            es.append(b)
            yield from visit(n, i + 1, b, es)
            es.pop()

    assert prod(PRIMES) > bound
    yield from visit(1, 0, bound.bit_length(), [])


@lru_cache(None)
def log_bounds(p):
    # Bounds for 4096 * log_2(p) from integer binary lengths.
    power = p**4096
    return power.bit_length() - 1, (power - 1).bit_length()


@lru_cache(None)
def term(i, exponent):
    p = PRIMES[i]
    lower, upper = log_bounds(p)
    e = exponent + 1
    return p**e, e * lower, e * upper, 1 << i, e


def threshold_lists(a, b):
    left, right = [], []
    for i in range(max(len(a), len(b))):
        x = a[i] if i < len(a) else 0
        y = b[i] if i < len(b) else 0
        if x != y:
            left.append(term(i, x))
            right.append(term(i, y))
    return sorted(left), sorted(right)


def prefix_test(left, right):
    low = high = le = re = 1
    lm = rm = 0
    for a, b in zip(left, right):
        low *= a[1]
        high *= b[2]
        le *= a[4]
        re *= b[4]
        lm |= a[3]
        rm |= b[3]
        if low < high and (lm != rm or le < re):
            return False
    return True


def divisors(exponents):
    values = [1]
    for prime, exponent in zip(PRIMES, exponents):
        values = [d * prime**j for d in values for j in range(exponent + 1)]
    return set(values)


def lower_polynomial(left, right, scale):
    # Cancel all unchanged Euler factors before expanding the remaining sums.
    coordinates = list(zip_longest(left, right, fillvalue=0))
    positive = divisors([x if x != y else 0 for x, y in coordinates])
    negative = divisors([y if x != y else 0 for x, y in coordinates])
    coefficients = {}
    for d in positive - negative:
        exponent = (d**scale - 1).bit_length()
        coefficients[exponent] = coefficients.get(exponent, 0) + 1
    for d in negative - positive:
        exponent = (d**scale).bit_length() - 1
        coefficients[exponent] = coefficients.get(exponent, 0) - 1
    support = [i for i, c in coefficients.items() if c]
    assert support
    return [coefficients.get(i, 0) for i in range(min(support), max(support) + 1)]


def certify_positive(coefficients):
    # Substitute w = 1/(1+y) and multiply by (1+y)^degree.
    degree = len(coefficients) - 1
    transformed = [
        sum(
            c * comb(degree - i, j)
            for i, c in enumerate(coefficients)
            if degree - i >= j and c
        )
        for j in range(degree + 1)
    ]
    return min(transformed) >= 0 and max(transformed) > 0


def near_one(coefficients, h, k):
    # k^degree P(1-(1-h/k)w)
    degree = len(coefficients) - 1
    return [
        sum(c * comb(i, j) for i, c in enumerate(coefficients) if i >= j and c)
        * (h - k) ** j
        * k ** (degree - j)
        for j in range(degree + 1)
    ]


def near_zero(coefficients, h, k):
    # k^degree P((h/k)w)
    return [
        c * h**j * k ** (len(coefficients) - 1 - j) for j, c in enumerate(coefficients)
    ]


# A uniform case records an earlier integer and the logarithm scale.
UNIFORM = {
    30240: (27720, 6),
    831600: (720720, 5),
    1108800: (1081080, 7),
    1663200: (1441440, 5),
    3326400: (2882880, 5),
    64864800: (61261200, 7),
    86486400: (73513440, 4),
    129729600: (122522400, 3),
    1470268800: (1396755360, 7),
    2572970400: (2327925600, 6),
    4410806400: (3491888400, 3),
    5145940800: (4655851200, 6),
    10291881600: (6983776800, 2),
}
# Two witnesses, a common scale K and the rational split in z=2^(-t/K).
SPLIT = {
    49008960: (43243200, 36756720, 48, 9857, 10000),
    931170240: (735134400, 698377680, 12, 9303, 10000),
    21416915520: (13967553600, 16062686640, 6, 7937, 10000),
}


def deep_beats(a, b):
    left, right = threshold_lists(a, b)
    return right[0][0] < left[0][0]


def reciprocal_square_sum(a):
    return prod(
        sum(Fraction(1, p ** (2 * j)) for j in range(e + 1)) for p, e in zip(PRIMES, a)
    )


def at_boundary(p, h, k):
    return sum(c * h**i * k ** (len(p) - 1 - i) for i, c in enumerate(p))


def verify():
    table = dict(sorted(canonical_below(N + 1)))
    assert len(table) == 2423 and N in table
    seen = []
    best = None
    capacity = 0
    counts = dict(endpoint=0, prefix=0, uniform=0, split=0)
    used = set()
    for n, a in table.items():
        tau = prod(x + 1 for x in a)
        high = tau > capacity
        deep = best is None or deep_beats(a, best)
        if n == N:
            assert not high and not deep
            winner_divisors = divisors(a)
            earlier_deep_divisors = divisors(table[26771144400])
            assert len(winner_divisors) == len(divisors(table[27935107200])) == 3072
            assert min(winner_divisors ^ earlier_deep_divisors) == 25
            assert 25 in earlier_deep_divisors
            prev = max((reciprocal_square_sum(b), m) for m, b in table.items() if m < N)
            score = reciprocal_square_sum(a)
            assert prev[1] == 27935107200
            assert score - prev[0] == Fraction(959310258175, 4818112083937152) > 0
            print(
                "At exponent -2 the strongest earlier canonical competitor is", prev[1]
            )
            print("Exact positive margin:", score - prev[0])
            break
        if deep:
            best = a
        if high:
            capacity = tau
        if deep or high:
            counts["endpoint"] += 1
            seen.append((n, a))
        elif any(prefix_test(*threshold_lists(b, a)) for _, b in reversed(seen)):
            counts["prefix"] += 1
        elif n in UNIFORM:
            m, K = UNIFORM[n]
            assert m < n and certify_positive(lower_polynomial(table[m], a, K))
            used.add(n)
            counts["uniform"] += 1
        else:
            m1, m2, K, h, k = SPLIT[n]
            assert m1 < n and m2 < n and 0 < h < k
            p = lower_polynomial(table[m1], a, K)
            q = lower_polynomial(table[m2], a, K)
            assert certify_positive(near_one(p, h, k)) and certify_positive(
                near_zero(q, h, k)
            )
            assert max(at_boundary(p, h, k), at_boundary(q, h, k)) > 0
            used.add(n)
            counts["split"] += 1
    assert used == set(UNIFORM) | set(SPLIT) and sum(counts.values()) == len(table) - 1
    print("Earlier canonical integers by certificate:", counts)
    print("Least counterexample:", N)


if __name__ == "__main__":
    verify()

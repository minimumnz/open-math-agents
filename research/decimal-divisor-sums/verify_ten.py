"""Evaluate every surviving term afresh at exact leading-digit endpoints."""

from fractions import Fraction
from functools import cache

from check_corners import gap


def below(base, ceiling):
    items = []
    value = 1
    while value < ceiling:
        items.append(value)
        value *= base
    return items


@cache
def verify(m, divisors, primes, depth):
    mixed = primes[:2] == (2, 5)
    base = 2 if mixed or 5 in primes else 5 if 2 in primes else 10
    mod = base**depth
    limit = 10**depth
    terms = []
    for d in divisors:
        if mixed:
            odd = below(primes[2], limit) if len(primes) == 3 else [1]
            fives = below(5, limit)
            for a, pa in enumerate(fives):
                for u, pu in enumerate(fives):
                    for z in odd:
                        if d * pa * pu * z >= limit:
                            break
                        terms.append(
                            (d * pu * z, 2**a, a, (m // d) * pow(pu * z, -1, mod))
                        )
        else:
            products = [1]
            for p in primes:
                products = [
                    k * v for k in products for v in below(p, (limit - 1) // k + 1)
                ]
            for k in products:
                if d * k < limit:
                    terms.append((d * k, 1, 0, (m // d) * pow(k, -1, mod)))

    edges = {Fraction(1)}
    for n, d, _, _ in terms:
        edge = Fraction(n, d) * Fraction(10) ** (-gap(n, d))
        edges.add(edge if edge == 1 else 10 * edge)
    for t in edges:
        residue = 0
        for n, d, a, coeff in terms:
            g = gap(n * t.denominator, d * t.numerator)
            if mixed:
                residue += coeff * pow(2, a + g, mod) * pow(5, g, mod)
            else:
                residue += coeff * pow(10, g, mod)
        if residue % mod == 0:
            raise ValueError((m, primes, depth, t))

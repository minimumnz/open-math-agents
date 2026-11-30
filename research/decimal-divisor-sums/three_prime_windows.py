"""Windows measured relative to the part of n coprime to a decimal prime."""

from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction
from functools import cache

from check_corners import gap
from two_primes import survives


@cache
def reflected(p, h, exponents):
    # p^e is removed from the reference length, and x=n/p^e.
    # exponents contains (prime,maximum) with -1 denoting an unrestricted exponent.
    b = 10 // p
    mod = p**h
    N = 10**h
    terms = [1]
    for q, e in exponents:
        if q == p:
            continue
        new = []
        for k in terms:
            z = 1
            j = 0
            while k * z < N and (e < 0 or j <= e):
                new.append(k * z)
                z *= q
                j += 1
        terms = new
    E = dict(exponents)[p]
    jumps = defaultdict(int)
    for k in terms:
        a = 0
        while k * b**a < N and (E < 0 or a <= E):
            den = p**a
            g = gap(k, den)
            mant = Fraction(k, den) * Fraction(10) ** (-g)
            if mant < 1:
                mant *= 10
                g -= 1
            val = pow(p, a + g, mod) * pow(b, g, mod) * pow(k, -1, mod)
            jumps[Fraction(1)] += 10 * val
            jumps[mant] -= 9 * val
            a += 1
    return survives(jumps, mod)


@cache
def upper(h, exponents):
    """Test the ordinary window at the digit length of the whole number."""
    N = 10**h
    M = (
        5
        if any(p == 2 for p, _ in exponents)
        else 2
        if any(p == 5 for p, _ in exponents)
        else 10
    ) ** h
    terms = [1]
    for p, e in exponents:
        new = []
        for k in terms:
            a = 0
            v = k
            while v < N and (e < 0 or a <= e):
                new.append(v)
                v *= p
                a += 1
        terms = new
    jumps = defaultdict(int)
    for k in terms:
        d = 10 ** (len(str(k)) - 1)
        val = d * pow(k, -1, M)
        jumps[Fraction(1)] += 10 * val
        jumps[Fraction(k, d)] -= 9 * val
    return survives(jumps, M)


def normalize(x):
    y = x * Fraction(10) ** (-gap(x.numerator, x.denominator))
    return y if y == 1 else 10 * y


@cache
def intervals(ps, es, h, ref, decimal_prime=None):
    """Recompute the residue from its defining sum at each exact endpoint."""
    p = decimal_prime or next((p for p in ps if p in (2, 5)), 1)
    mod = (p if ref else 10 // p) ** h
    terms = [(1, 1, 0)]
    for prime, e in zip(ps, es):
        vals = []
        for n, d, a in terms:
            z = 1
            j = 0
            if prime == p and ref:
                while n * (10 // p) ** j < 10**h and (e < 0 or j <= e):
                    vals.append((n, p**j, j))
                    j += 1
            else:
                while n * z * (10 // p) ** a < 10**h and (e < 0 or j <= e):
                    vals.append((n * z, d, a))
                    z *= prime
                    j += 1
        terms = vals
    edges = sorted({Fraction(1), *(normalize(Fraction(n, d)) for n, d, a in terms)})
    live = []
    for t in edges:
        acc = 0
        for n, d, a in terms:
            g = gap(n * t.denominator, d * t.numerator)
            if ref:
                acc += pow(p, a + g, mod) * pow(10 // p, g, mod) * pow(n, -1, mod)
            else:
                acc += pow(10, g, mod) * pow(n, -1, mod)
        live.append(acc % mod == 0)
    return edges, live


def compatible(ps, es, h):
    """Can both windows have zero residue for the same leading digits?"""
    upper, up = intervals(ps, es, h, False)
    lower, lo = intervals(ps, es, h, True)
    if not any(up) or not any(lo):
        return False
    j = next(j for j, p in enumerate(ps) if p in (2, 5))
    if es[j] < 0:
        return True
    k = ps[j] ** es[j]
    for t in {*lower, *(normalize(t / k) for t in upper)}:
        if (
            lo[bisect_right(lower, t) - 1]
            and up[bisect_right(upper, normalize(k * t)) - 1]
        ):
            return True
    return False

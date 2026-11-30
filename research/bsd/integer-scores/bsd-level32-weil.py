"""Exact finite Weil transformations for the level-32 CM theta series.

The lattice (2+2i) Z[i] has Gram matrix diag(16,16). Its dual modulo the
lattice is (Z/16)^2 with Q(u,v)=(u²+v²)/32. The element 1 has coordinates
(4,-4) modulo 16. The real-part harmonic theta series is odd in its coset.
All arithmetic below is in Z[zeta_32,1/2], with zeta_32^16 = -1.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from math import gcd
from typing import NamedTuple


class Vector(NamedTuple):
    numerator: dict[tuple[int, int, int], int]
    denominator: int


def normalized(terms, denominator):
    terms = {index: n for index, n in terms.items() if n}
    factor = gcd(denominator, *terms.values())
    return Vector({index: n // factor for index, n in terms.items()}, denominator // factor)


def add_root(terms, u, v, exponent, value):
    exponent %= 32
    terms[u, v, exponent % 16] += value if exponent < 16 else -value


def transform_t(vector):
    terms = defaultdict(int)
    for (u, v, k), n in vector.numerator.items():
        add_root(terms, u, v, k + u*u + v*v, n)
    return normalized(terms, vector.denominator)


def transform_s(vector):
    """The weight-two transform is i/16 times the positive finite Fourier transform."""
    first = defaultdict(int)
    for (u, v, k), n in vector.numerator.items():
        for j in range(16):
            add_root(first, j, v, k + 2*u*j, n)
    second = defaultdict(int)
    for (u, v, k), n in first.items():
        if n:
            for j in range(16):
                add_root(second, u, j, k + 8 + 2*v*j, n)
    return normalized(second, 16 * vector.denominator)


def projective(c, d):
    """Choose one representative for a primitive bottom row modulo odd units."""
    return min(((t*c) % 32, (t*d) % 32) for t in range(1, 32, 2))


def cusp_path(a, b):
    """Bottom rows for the oriented Farey edges from infinity to a/b."""
    p, q, prev_p, prev_q = 1, 0, 0, 1
    while b:
        k, remainder = divmod(a, b)
        t, u = k*p + prev_p, k*q + prev_q
        det = p*u - t*q
        assert abs(det) == 1
        yield projective(q, det*u)
        prev_p, prev_q, p, q = p, q, t, u
        a, b = b, remainder


def chi136(a):
    if gcd(a, 136) != 1:
        return 0
    two_part = 1 if a % 8 in (1, 7) else -1
    return two_part * (1 if pow(a, 8, 17) == 1 else -1)


def verify_cusp_sum(rows):
    rows = sorted(rows)
    chain = Counter()
    units = [a for a in range(136) if gcd(a, 136) == 1]
    assert len(units) == 64
    for a in units:
        weight = chi136(a)
        for row in cusp_path(a, 136):
            chain[row] += weight

    basis = {}

    def reduce_row(v):
        for pivot in sorted(basis):
            if v[pivot]:
                multiple = v[pivot]
                v = [x-multiple*y for x, y in zip(v, basis[pivot])]
        return v

    for c, d in rows:
        reversal = [(c, d), projective(d, -c)]
        triangle = [(c, d), projective(d, -c-d), projective(-c-d, c)]
        for relation in (reversal, triangle):
            counts = Counter(relation)
            v = reduce_row([Fraction(counts[row]) for row in rows])
            for pivot, value in enumerate(v):
                if value:
                    basis[pivot] = [x/value for x in v]
                    break

    assert len(basis) == 39
    assert not any(reduce_row([Fraction(chain[row]) for row in rows]))
    print('The chi_136 sum of 64 cusp paths vanishes modulo the Manin relations')


def verify():
    identity = projective(0, 1)
    initial = Vector({(4, 12, 0): 1, (12, 4, 0): -1}, 1)
    vectors = {identity: initial}
    pending = deque([identity])
    edges = 0
    while pending:
        c, d = pending.popleft()
        vector = vectors[c, d]
        for row, transform in [((d, -c), transform_s), ((c, c+d), transform_t)]:
            dest = projective(*row)
            image = transform(vector)
            if dest in vectors:
                assert vectors[dest] == image, ((c, d), dest, transform.__name__)
            else:
                vectors[dest] = image
                pending.append(dest)
            edges += 1
    all_rows = {projective(c, d) for c in range(32) for d in range(32) if c%2 or d%2}
    assert set(vectors) == all_rows and len(vectors) == 48 and edges == 96
    assert all((0, 0, k) not in v.numerator for v in vectors.values() for k in range(16))
    print(f'{len(vectors)} projective rows and {edges} generator transitions verified exactly')
    verify_cusp_sum(vectors)


if __name__ == '__main__':
    verify()

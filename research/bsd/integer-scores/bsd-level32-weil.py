"""Exact finite Weil transformations for the level-32 CM theta series.

The lattice (2+2i) Z[i] has Gram matrix diag(16,16). Its dual modulo the
lattice is (Z/16)^2 with Q(u,v)=(u²+v²)/32. The element 1 has coordinates
(4,-4) modulo 16. The real-part harmonic theta series is odd in its coset.
All arithmetic below is in Z[zeta_32,1/2], with zeta_32^16 = -1.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from math import gcd, isqrt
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


def character(discriminant, a):
    """Kronecker symbol (D/a) for a positive fundamental discriminant D."""
    if a == 0:
        return int(discriminant == 1)
    if gcd(discriminant, a) != 1:
        return 0
    sign = 1
    while a % 2 == 0:
        if discriminant % 8 in (3, 5):
            sign = -sign
        a //= 2
    u, v = discriminant % a, a
    while u:
        while u % 2 == 0:
            if v % 8 in (3, 5):
                sign = -sign
            u //= 2
        if u % 4 == v % 4 == 3:
            sign = -sign
        u, v = v % u, u
    return sign


def weighted_path(n, rows):
    discriminant = n if n % 4 == 1 else 4*n
    chain = Counter()
    for a in range(discriminant):
        weight = character(discriminant, a)
        if weight:
            for row in cusp_path(a, discriminant):
                chain[row] += weight
    return [Fraction(chain[row]) for row in rows]


def reduce_row(v, basis):
    for pivot in sorted(basis):
        if v[pivot]:
            multiple = v[pivot]
            v = [x-multiple*y for x, y in zip(v, basis[pivot])]
    return v


def manin_basis(rows):
    basis = {}
    for c, d in rows:
        reversal = [(c, d), projective(d, -c)]
        triangle = [(c, d), projective(d, -c-d), projective(-c-d, c)]
        for relation in (reversal, triangle):
            counts = Counter(relation)
            v = reduce_row([Fraction(counts[row]) for row in rows], basis)
            for pivot, value in enumerate(v):
                if value:
                    basis[pivot] = [x/value for x in v]
                    break
    assert len(basis) == 39
    return basis


def verify_cusp_sum(rows, twist):
    rows = sorted(rows)
    basis = manin_basis(rows)
    assert sum(character(136, a) != 0 for a in range(136)) == 64
    assert not any(reduce_row(weighted_path(34, rows), basis))
    print('The chi_136 sum of 64 cusp paths vanishes modulo the Manin relations')
    if twist is None:
        return
    if twist < 2 or any(twist % (p*p) == 0 for p in range(2, isqrt(twist)+1)):
        raise ValueError('The twist must be a squarefree integer at least two')
    reference = reduce_row(weighted_path(3, rows), basis)
    target = reduce_row(weighted_path(twist, rows), basis)
    pivot = next(i for i, v in enumerate(reference) if v)
    factor = target[pivot]/reference[pivot]
    if all(x == factor*y for x, y in zip(target, reference)):
        print(f'C_{twist}: the signed path sum is {factor} times the C_3 sum')
    else:
        print(f'C_{twist}: independent coordinates in the Manin quotient: {target}')


def verify(twist=None):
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
    verify_cusp_sum(vectors, twist)


if __name__ == '__main__':
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--twist", type=int, help="also reduce the signed path for this squarefree parameter")
    verify(parser.parse_args().twist)

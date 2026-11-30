"""Verify the finite certificates for Lowell's divisor-record conjecture.

Run with unmodified Python 3.10+ and the adjacent certificates.json file.
Only the standard library is used. All comparisons are exact.
"""
import json
from bisect import bisect_left
from fractions import Fraction
from functools import lru_cache
from math import isqrt, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled.")


def trial_prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def verify_prime(pair):
    p, a = pair
    if a == -1:
        assert trial_prime(p)
    else:
        assert p > 2 and p % 2 and a > 0
        two_part = (p - 1) & -(p - 1)
        assert two_part**2 > p and pow(a, (p - 1) // 2, p) == p - 1
    return p


def verify_cover(rows):
    j = 1021
    for row in rows:
        assert row['lo'] == j
        small = list(map(verify_prime, row['small']))
        large = list(map(verify_prime, row['large']))
        assert small == sorted(set(small)) and len(small) == 8
        assert large == sorted(set(large)) and len(large) == 4
        assert small[-1] < large[0] and large[-1] <= j
        assert prod(small[1:]) < prod(large)
        assert j <= row['hi'] < small[0]**2
        j = row['hi'] + 1
    assert j >= 2**170


PRIMES = tuple(p for p in range(2, 2050) if trial_prime(p))


@lru_cache(None)
def factors(n):
    out = {}
    for p in PRIMES:
        if p*p > n:
            break
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
    if n > 1:
        assert trial_prime(n)
        out[n] = 1
    return out


def earlier_witnesses(signatures):
    witnesses = []
    for runs in signatures:
        assert all(e > 0 and count > 0 for e, count in runs)
        es = [e for e, count in runs for _ in range(count)]
        assert len(es) <= len(PRIMES)
        witnesses.append((prod(p**e for p, e in zip(PRIMES, es)), prod(e+1 for e in es)))
    return sorted(set(witnesses))


def deep_beats(a, b, base):
    different = [p for p in a.keys() | b.keys() if a.get(p, 0) != b.get(p, 0)]
    assert different
    def first_power(p):
        return p**(base.get(p, 0) + min(a.get(p, 0), b.get(p, 0)) + 1)
    p = min(different, key=first_power)
    return a.get(p, 0) > b.get(p, 0)


def verify_blocks(witnesses):
    powers = {}
    for p in PRIMES:
        u = p
        while u <= 1021:
            powers[u] = p
            u *= p
    assert 1021 in powers
    survivors = []
    base, lcm, tau = {}, 1, 1
    scanned = deep = 0
    for u, p in sorted(powers.items()):
        best = None
        for s in range(1, p):
            n = lcm*s
            a = factors(s)
            scanned += 1
            if best is not None and not deep_beats(a, best, base):
                continue
            best = a
            deep += 1
            num = tau * prod(base.get(q, 0) + e + 1 for q, e in a.items())
            den = prod(base.get(q, 0) + 1 for q in a)
            assert num % den == 0
            d = num // den
            # A witness only excludes a candidate after direct comparison.
            i = bisect_left(witnesses, (n, 0)) - 1
            if i >= 0 and witnesses[i][0] < n and witnesses[i][1] >= d:
                continue
            survivors.append(n)
        e = base.get(p, 0)
        lcm *= p
        tau = tau // (e+1) * (e+2)
        base[p] = e+1
    return scanned, deep, survivors


def canonical_below(bound):
    if bound <= 1:
        return
    def visit(n, i, limit, es):
        yield n, tuple(es)
        for b in range(1, limit+1):
            n *= PRIMES[i]
            if n >= bound:
                break
            es.append(b)
            yield from visit(n, i+1, b, es)
            es.pop()
    assert prod(PRIMES) > bound
    yield from visit(1, 0, bound.bit_length(), [])


def log_interval(x):
    t = (x-1)/(x+1)
    assert 0 <= t <= Fraction(1, 3)
    a = 2*sum(t**(2*j+1)/(2*j+1) for j in range(40))
    return a, a + 2*t**81/(81*(1-t*t))


LOG2 = log_interval(Fraction(2))


@lru_cache(None)
def term(i, exponent):
    p = PRIMES[i]
    k = p.bit_length()-1
    a, b = log_interval(Fraction(p, 1 << k))
    l, u = (1 << 80)*(a+k*LOG2[0]), (1 << 80)*(b+k*LOG2[1])
    e = exponent+1
    return (p**e, e*l.__floor__(), e*u.__ceil__(), 1 << i, e)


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


def product_polynomial(exponents):
    coefficients = {0: 1}
    for d in exponents:
        for j, c in list(coefficients.items()):
            coefficients[j+d] = coefficients.get(j+d, 0) - c
    return coefficients


def polynomial_test(left, right, scale, degree):
    assert scale >= 1
    # Exact floor and ceiling of scale*log2(base), including powers of two.
    low = [(a[0]**scale).bit_length()-1 for a in left]
    high = [(b[0]**scale-1).bit_length() for b in right]
    c = product_polynomial(low)
    for j, h in product_polynomial(high).items():
        c[j] = c.get(j, 0)-h
    c = {j:h for j, h in c.items() if h}
    assert c and max(c) <= degree
    terms = [(degree-j, h) for j, h in c.items()]
    positive = False
    for i in range(degree+1):
        value = sum(h for _, h in terms)
        assert value >= 0
        positive |= value > 0
        terms = [(k, h*(k-i)//(i+1)) for k, h in terms if i < k]
        if not terms:
            break
    assert positive


def verify_pairs(candidates, certificates):
    exceptional = {(n, m): v for n, m, v in certificates}
    count = extra = 0
    for n in candidates:
        fa = factors(n)
        a = tuple(fa.get(p, 0) for p in PRIMES[:len(fa)])
        assert n == prod(p**e for p, e in zip(PRIMES, a))
        tau = prod(e+1 for e in a)
        for m, b in canonical_below(n):
            count += 1
            assert m < n and prod(e+1 for e in b) < tau
            left, right = threshold_lists(a, b)
            if prefix_test(left, right):
                continue
            polynomial_test(left, right, *exceptional.pop((n, m)))
            extra += 1
    assert not exceptional
    return count, extra


def main():
    data = json.loads(Path(__file__).with_name('certificates.json').read_text())
    verify_cover(data['cover'])
    checked, deep, candidates = verify_blocks(earlier_witnesses(data['earlier_signatures']))
    assert candidates == data['candidate_list']
    pairs, extra = verify_pairs(candidates, data['polynomial_certificates'])
    print(f"{len(data['cover'])} prime intervals verified")
    print(f"{checked} candidates in lcm blocks, {deep} deep records, {len(candidates)} survivors")
    print(f"{pairs} earlier canonical comparisons, including {extra} polynomial certificates")
    print(f"Largest universal record: {candidates[-1]}")


if __name__ == '__main__':
    main()

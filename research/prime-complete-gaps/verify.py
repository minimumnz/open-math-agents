"""Independently sieve the prime supports and verify the next primes with FLINT."""
from math import isqrt
from sys import argv
from flint import fmpz


def smooth(limit, ps):
    if not ps:
        yield 1
        return
    p = ps[-1]
    v = 1
    while v <= limit:
        for cofactor in smooth(limit // v, ps[:-1]):
            yield v * cofactor
        v *= p


def main(bound):
    support = []
    primorial = 1
    values = []
    p = 1
    while True:
        p += 1
        if any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            continue
        primorial *= p
        if primorial > bound:
            break
        support.append(p)
        values.extend(primorial * u for u in smooth(bound // primorial, support))
    values.sort()
    hits = []
    for x, y in zip(values, values[1:]):
        assert x < y
        # A single prime below y separates the two entries. FLINT checks
        # primality independently of the Miller–Rabin routine in census.cpp.
        p = x + 1
        while not fmpz(p).is_prime():
            p += 2
        if p > y:
            hits.append((x, y, p))
    print(len(values), 'prime-complete integers')
    print('adjacent equal-next-prime pairs:', hits)
    assert hits == [pair for pair in [(32, 36, 37), (90, 96, 97),
                                      (480, 486, 487), (4608, 4620, 4621)]
                    if pair[1] <= bound]


if __name__ == '__main__':
    main(int(argv[1]) if len(argv) > 1 else 2**64 - 1)

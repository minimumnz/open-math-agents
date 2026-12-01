"""Independently certify all divisor counts through the first mismatch."""
import argparse
from functools import cache
from math import gcd, isqrt, prod
from collections import Counter
import subprocess


@cache
def prime(p):
    if p < 2:
        return False
    if p < 1000000:
        return all(p % d for d in range(2, isqrt(p) + 1))
    # Lucas primality criterion, allowing separate witnesses for each q.
    factors = certified_factorization(p - 1)
    for q, _ in factors:
        for a in range(2, p):
            if pow(a, p - 1, p) == 1 and gcd(pow(a, (p - 1) // q, p) - 1, p) == 1:
                break
        else:
            return False
    return True


@cache
def certified_factorization(n):
    output = subprocess.check_output(["factor", "--", str(n)], text=True)
    factors = sorted(Counter(map(int, output.split(":", 1)[1].split())).items())
    if any(e <= 0 or not prime(p) for p, e in factors):
        raise ValueError(f'uncertified factor of {n}')
    if prod(p**e for p, e in factors) != n:
        raise ValueError(f'incorrect factorization of {n}')
    return factors


def tau(n):
    return prod(e + 1 for _, e in certified_factorization(n))


def review(n):
    if n < 1:
        raise ValueError('the center must be positive')
    counts = []
    for r in range(1, n):
        left, right = tau(n-r), tau(n+r)
        if left != right:
            print(n, 'radius', r-1, 'matches', counts, 'first failure', r,
                  'arguments', n-r, n+r, 'counts', left, right)
            return
        counts.append(left)
    print(n, 'radius', n-1, 'matches', counts, 'boundary', n)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('centers', type=int, nargs='+')
    for n in parser.parse_args().centers:
        review(n)

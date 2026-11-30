"""Exact densities of the first successful shift by finite inclusion-exclusion."""
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod
import sys

def primes_through(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]

def mass(i):
    primes = primes_through(i*i)
    previous = range(2+i%2,i,2)
    total = 0
    for k in range(len(previous)+1):
        for old in combinations(previous,k):
            shifts = (*old,i)
            allowed = prod(p-len({j%p for j in shifts if p <= j*j}) for p in primes)
            total += (-1)**k * allowed
    return Fraction(total,prod(primes))

if __name__ == '__main__':
    running = Fraction(0)
    print('shift,numerator,denominator,cumulative_density')
    for i in range(2,int(sys.argv[1])+1):
        exact = mass(i)
        running += exact
        print(f'{i},{exact.numerator},{exact.denominator},{float(running):.12f}')

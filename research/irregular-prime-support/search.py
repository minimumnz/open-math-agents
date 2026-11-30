"""Check Euler pairs (p, k) with even 2 <= k <= p-3 modulo p squared.
Example: uv run --with python-flint python search.py 5 100000
"""
from math import isqrt
from sys import argv
from flint import nmod_poly

def search(start, stop):
    sieve = bytearray([1])*(stop+1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(stop)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes(1+(stop-p*p)//p)
    primes = pairs = squares = 0
    for p in range(max(5,start),stop+1):
        if not sieve[p]:
            continue
        primes += 1
        modulus, degree = p*p, (p-3)//2
        coeff = [1]*(degree+1)
        factorial = 1
        for k in range(2, 2*degree+1):
            factorial = factorial*k % modulus
        coeff[degree] = pow(factorial,-1,modulus)
        for j in range(degree,0,-1):
            coeff[j-1] = coeff[j]*(2*j)*(2*j-1) % modulus
        secant = nmod_poly(coeff,modulus).inverse_series_trunc(degree+1)
        for j in range(1,degree+1):
            value = int(secant[j])
            if value % p == 0:
                pairs += 1
            if value == 0:
                squares += 1
                print('square', p, 2*j, flush=True)
    return primes,pairs,squares

if __name__=='__main__':
    print('primes, first-order pairs, square-divisible pairs:',*search(*map(int,argv[1:])))

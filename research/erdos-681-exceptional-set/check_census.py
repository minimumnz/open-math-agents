"""Independent trial-division check of the scan's counts at small cutoffs."""
from math import isqrt
from pathlib import Path
import csv
import sys

def least_factor(n):
    for p in range(2, isqrt(n)+1):
        if n % p == 0:
            return p
    return n

def exceptional(n):
    i = 2
    while i**4 < n+i:
        p = factors[n+i]
        if i*i < p < n+i:
            return False
        i += 1
    return True

with Path(sys.argv[1]).open() as f:
    records = {int(r['limit']):(int(r['count']),int(r['last_exception'])) for r in csv.DictReader(f)}
upper = max(k for k in records if k <= 100_000)
factors = [least_factor(x) for x in range(upper+100)]
count, last = 0, 0
for n in range(1,upper+1):
    if exceptional(n):
        count += 1
        last = n
    if n in records:
        assert records[n] == (count,last), (n,count,last)
print('Independent trial-division census matched through',upper)

def verify_tail(limit, last):
    high = limit + 2*isqrt(isqrt(limit))+10
    root = isqrt(high)
    isprime = bytearray([1]) * (root+1)
    isprime[:2] = bytes(2)
    least = list(range(last,high+1))
    for p in range(2,root+1):
        if not isprime[p]:
            continue
        for j in range(p*p,root+1,p):
            isprime[j] = 0
        for j in range(max(p*p,(last+p-1)//p*p),high+1,p):
            if least[j-last] == j:
                least[j-last] = p
    for n in range(last,limit+1):
        i = 2
        while i**4 < n+i:
            if i*i < least[n+i-last] < n+i:
                break
            i += 1
        assert (i**4 >= n+i) == (n == last), (n,last,limit)

for limit, (_,last) in records.items():
    if limit > upper:
        verify_tail(limit,last)
print('Independent direct-shift check matched the last exception at every larger cutoff')

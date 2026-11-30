"""Reproduce Shannon's sequence using the first unused multiple of each prime."""
from array import array

import sys

def sequence(count):
    values = array('I', [0, 1, 2, 3])
    seen = bytearray(max(100, 4 * count))
    seen[1:4] = bytes([1, 1, 1])
    least = {}
    spf = array('I', range(len(seen)))
    for p in range(2, int(len(spf) ** .5) + 1):
        if spf[p] == p:
            for x in range(p * p, len(spf), p):
                if spf[x] == x:
                    spf[x] = p
    by_parity = [2, 3]
    for _ in range(3, count):
        target = by_parity[1 - values[-1] % 2]
        factors = target
        best = None
        while factors > 1:
            if factors >= len(spf):
                raise ValueError('Increase the sieve bound')
            p = spf[factors]
            while factors % p == 0:
                factors //= p
            m = least.get(p, p)
            while m < len(seen) and seen[m]:
                m += p
            least[p] = m
            best = m if best is None else min(best, m)
        if best >= len(seen):
            raise ValueError('Increase the sieve bound')
        values.append(best)
        seen[best] = 1
        by_parity[best % 2] = best
    return values

if __name__ == '__main__':
    a = sequence(int(sys.argv[1]))
    data = array('I', [0]) * (max(a) + 1)
    for n, m in enumerate(a):
        data[m] = n
    print('terms', len(a)-1, 'max', max(a), 'first missing positive', next(i for i in range(1,len(data)) if not data[i]))
    print('prime, exponent, position of doubled power, previous term, following term, escapes even run')
    for p in [3,5,7,11,13,17,19,23,29,31]:
        j, m = 1, 2*p
        while m < len(data):
            n = data[m]
            if 1 < n < len(a)-1:
                print(p,j,n,a[n-1],a[n+1],int(a[n-1]%2==0 or a[n+1]%2==1))
            m *= p
            j += 1

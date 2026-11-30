"""Compare direct weighted path sums, connected matching counts and the OEIS diagonal."""
from fractions import Fraction as F
from functools import cache
from math import comb, factorial


@cache
def prefix(x, y, down, k):
    if y < 0 or y > x:
        return F(0)
    if x == 0:
        return F(1)
    peak = F(x, y) + k if down and y else F(1)
    return prefix(x - 1, y - 1, False, k) * peak + prefix(x - 1, y + 1, True, k)


def matching_counts(m, k):
    total, log = [F(1)], [F(0)]
    for j in range(1, m + 1):
        total.append(total[-1] * F((2*j-1)*(k+2*j-1), 2*j))
        log.append(total[j] - sum((i * log[i] * total[j-i] for i in range(1,j)), F(0))/j)
    return 2*m*log[m], 2*m*total[m]


def finite_difference(values):
    n = len(values)-1
    return sum((-1)**(n-k) * comb(n,k) * term for k,term in enumerate(values))/factorial(n)


def coefficient(m, n):
    s = [F(comb(2*j,j),2**j) for j in range(m+1)]
    poly = s.copy()
    for _ in range(n):
        poly = [sum(poly[i]*s[j-i] for i in range(j)) for j in range(m+1)]
    return poly[-1]


known = [1,6,217,13997,1283817,151778430]
print('n  a(n)  connected fraction')
for n in range(1,13):
    m = 2*n
    connected, all_objects = zip(*(matching_counts(m,k) for k in range(n+1)))
    direct = [prefix(2*m,0,False,k) for k in range(n+1)]
    assert list(connected) == direct
    a, unconstrained = map(finite_difference, (connected, all_objects))
    assert unconstrained == F(2*m*comb(2*m,m)*factorial(m),4**m*factorial(n))*coefficient(m,n)
    assert a.denominator == 1 and (n>=len(known) or a==known[n])
    print(n, a, float(a/unconstrained))

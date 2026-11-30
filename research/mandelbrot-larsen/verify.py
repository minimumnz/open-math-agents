"""Check the partition expansion, ray bounds and three-bit coefficient survivors.
Run with: uv run --with python-flint python verify.py
"""
from fractions import Fraction
from math import gcd, prod
from flint import fmpz_poly

def binary_positions(n):
    return [i for i in range(n.bit_length()) if n & (1 << i)]

def recurrence(limit):
    rows = [fmpz_poly([]), fmpz_poly([0,1])]
    for n in range(2, limit + 1):
        row = sum((rows[i]*rows[n-i] for i in range(1,(n+1)//2)), fmpz_poly([]))*2
        if n%2 == 0:
            half = rows[n//2]
            row += half*(half+(1<<(n-1)))
        rows.append(row)
    return rows

def partition_expansion(n):
    coeff = [Fraction(0)]*(n+1)
    def descend(i, weight, degree, exponent, term):
        if weight == 0:
            coeff[degree] -= term*(1<<(2*n-1))
            return
        if 1<<i > weight:
            return
        z = exponent/2
        binomial = Fraction(1)
        for m in range((weight>>i)+1):
            rest = weight-(m<<i)
            if rest % (2<<i) == 0:
                descend(i+1, rest, degree+m, z-m, term*binomial*(-1)**m)
            binomial *= (z-m)/(m+1)
    descend(0,n,0,Fraction(1),Fraction(1))
    return coeff

def prefixes(n):
    total = 0
    for i in binary_positions(n)[:-1]:
        total += 1<<i
        yield total

def main():
    rows = recurrence(385)
    for n,row in enumerate(rows[1:],1):
        bits = binary_positions(n)
        expected = (1<<(2*n-1-len(bits)-sum(bits)))*prod(2*s-1 for s in prefixes(n))
        assert all(row[i] == 0 for i in range(len(bits)))
        assert row[len(bits)] == expected
        if n<=40:
            assert partition_expansion(n) == [int(row[i]) for i in range(n+1)]
        e = n%2
        if n<=1:continue
        base=n-e
        r=(base & -base).bit_length()-1
        u=base>>r
        content=abs(int(row.content()))
        assert (content & -content) == 1<<(len(bits)-1)
        odd=content//(content & -content)
        assert gcd((1<<r)-1,prod(2*s+2*e-1 for s in prefixes(u)))%odd == 0
        if len(bits)==3 and e==1:
            assert content==4
            if r%6==0: assert row[3+bits[2]-bits[1]]%3 != 0
    print('All coefficients through 40, minimum coefficient and content bounds through 385 verified.')
if __name__=='__main__':main()

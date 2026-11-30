"""Check the exclusion at every interval by evaluating its left endpoint directly."""
from fractions import Fraction
from flint import fmpz
from two_primes import unit_corner, mixed_corner


def gap(n,d):
    """Smallest integer g such that 10^g >= n/d (g can be negative)."""
    g = len(str(n))-len(str(d))
    if n*10**max(0,-g) > d*10**max(0,g):
        g += 1
    return g


def verify(p,q,H,A,B):
    mixed=(p,q)==(2,5)
    base=2 if mixed or 5 in (p,q) else 5 if p==2 else 10
    modulus=base**H
    data=[]
    edges={Fraction(1)}
    for a in range(A+1):
        for b in range(B+1):
            if mixed:
                if 5**(a+b)>=10**H:
                    continue
                n,d=5**b,2**a
            else:
                n,d=p**a*q**b,1
                if n>=10**H:
                    continue
            g=gap(n,d)
            edge=Fraction(n,d)*Fraction(10)**(-g)
            if edge<1:
                edge*=10
            edges.add(edge)
            data.append((n,d,a,b))
    for t in edges:
        residue=0
        for n,d,a,b in data:
            g=gap(n*t.denominator,d*t.numerator)
            if mixed:
                residue+=pow(2,a+g,modulus)*pow(5,g-b,modulus)
            else:
                residue+=pow(10,g,modulus)*pow(n,-1,modulus)
        if residue%modulus==0:
            raise ValueError((p,q,H,t))


def run():
    count=0
    for p,maxq in [(2,99),(3,9),(5,9999),(7,9)]:
        for q in range(p+1,maxq+1):
            if not fmpz(q).is_prime():
                continue
            for h in range(1,27):
                live,A,B=mixed_corner(h) if (p,q)==(2,5) else unit_corner(p,q,h)
                if not live:
                    verify(p,q,h,A,B)
                    count+=1
                    break
            else:
                raise ValueError((p,q))
    print(count,'prime-pair corners verified')


if __name__=='__main__':
    run()

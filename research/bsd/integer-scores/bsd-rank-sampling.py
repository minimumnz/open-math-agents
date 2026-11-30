"""Compute two integer scores from the Euler coefficients of a rational elliptic curve.

The input limit at index m is N=16**m. For c=1,2 the score divided by N**3
approximates L(1+c/m) to exponential accuracy as m grows. Under modularity,
their ratio tends to 2**ord(L,1). See integer_scores for the exact weights.

For a proof, let P interpolate the entire L-function on the m+1 equally
spaced real nodes 4-j/m, j=0,...,m. Write M=max |L(z)| on |z-4|=8.
At x=1+c/m the Cauchy interpolation remainder is at most
(8/5) M (3/7)^(m+1). In the contour formula each numerator factor
|x-node| is at most 3, and each denominator |z-node| is at least 7.

The Newton forward differences of n^(-s) at these nodes multiply n^(-4)
by (n^(1/m)-1)^k. Since x has grid index K=3m-c, its interpolant is
n^(-4) sum_{k<=m} binom(K,k) (n^(1/m)-1)^k. Absolute convergence at
the nodes justifies summing this identity against the a_n. All binomial
coefficients are nonnegative and sum to at most 8^m. Each power is <=n.
Hasse and multiplicativity give |a_n|<=d(n)*sqrt(n)<=2n. Discarding
n>N=16^m therefore costs <=2*8^m/N. Rounding n^(1/m)-1 down to the
nearest multiple of 1/N changes each power by at most m*n/N, and hence
the whole sum by <=4m*8^m/N. Finally rounding each weight down after
multiplication by N^3 costs <=2/N in the normalized score.

Thus |score/N^3 - L(1+c/m)| <= (2M+4m+4)*2^(-m). If the central order
is r, both scores divided by N^3, then multiplied by m^r, tend to c^r
times the same nonzero leading coefficient. The integer rank-r window is
4*|B-2^r A|<2^r |A|. Distinct powers of two have disjoint windows, so
the algebraic-rank window recurs at arbitrarily large indices exactly when
weak BSD holds. This equivalence uses classical modularity. Proving its
arithmetic recurrence for all curves is open.

For the three comparison curves run python bsd-rank-sampling.py --gp /path/to/gp.
"""

import argparse
from fractions import Fraction
from math import comb, factorial
from subprocess import run


def floor_root(n, m):
    """Integer Newton iteration, starting at a power of two above the root."""
    x = 1 << ((n.bit_length() + m - 1)//m)
    while True:
        y = ((m-1)*x + n//x**(m-1))//m
        if y >= x:
            return x
        x = y


def integer_scores(m, curves):
    """Return the two exact scores for each array of a_n (indexed from zero)."""
    if m < 2:
        raise ValueError("m must be at least 2")
    limit = 16**m
    if any(len(coeff) <= limit for coeff in curves):
        raise ValueError(f"missing coefficients through {limit}")
    root_scale = limit**m
    scale = limit**3
    # Coefficients of the numerator in the variable floor(N*n^(1/m)) - N.
    rows = [[comb(3*m-c,k)*limit**(m-k) for k in range(m+1)] for c in (1, 2)]
    scores = [[0, 0] for _ in curves]
    for n in range(1, limit+1):
        if all(coeff[n] == 0 for coeff in curves):
            continue
        v = floor_root(n*root_scale, m) - limit
        den = n**4 * root_scale
        for i, row in enumerate(rows):
            value = 0
            for a in reversed(row):
                value = value*v + a
            weight = value*scale//den
            for score, coeff in zip(scores, curves):
                score[i] += coeff[n]*weight
    return scores


def coefficients(gp, limit):
    program = ('E=ellinit([1,-1,0,-79,289]);\n'
               f'A=ellan(E,{limit});\n'
               f'for(n=1,{limit},print(A[n]));\nquit\n')
    result = run([gp, '-fq', '-s', '128M'], input=program, capture_output=True, text=True, check=True)
    if result.stderr.strip():
        raise RuntimeError(result.stderr)
    a = [0] + list(map(int, result.stdout.splitlines()))
    assert len(a) == limit+1 and a[1:4] == [1, -1, -3]
    curves = [a]
    for d, primes in [(41, [41]), (201, [3, 67])]:
        chi = [1]*d
        for p in primes:
            residues = {x*x % p for x in range(1, p)}
            for n in range(d):
                chi[n] *= 0 if n % p == 0 else (1 if n % p in residues else -1)
        curves.append([an*chi[n % d] for n, an in enumerate(a)])
    return curves


def verify_blocks(gp):
    """Certify whole ranges of indices using enclosures for the three actual L-functions."""
    from flint import arb, ctx
    from pathlib import Path
    import sys

    check = Path(__file__).with_name("bsd-234446-moment-certificate.py")
    run([sys.executable, str(check), "--central-cluster", "--twist41", "--twist201",
         "--gp", gp], check=True)
    ctx.prec = 150
    for d in (1, 41, 201):
        alpha = 2*arb.pi()/arb(234446*d*d).sqrt()
        # On |s-4|=8, |s|<=12, -4<=Re(s)<=12. The Weierstrass product gives
        # |1/Gamma(s)|<=12*exp(12+144), since sum n^-2<2 and Euler's gamma<1.
        # The split Mellin integral is bounded by integrating t^11*exp(-alpha*t).
        circle = (12*arb(156).exp()*4*factorial(11) /
                  (alpha**16*(1-(-alpha).exp())**2))
        assert circle < (arb(10)**125 if d == 1 else arb(10)**185)
        # Cauchy on the unit disk about 1 bounds every Taylor coefficient of L.
        # Here |s|<=2, 0<=Re(s)<=2 and both exponents in the Mellin integrand
        # are <=1, giving the bound also used for central_cluster().
        unit_circle = 2*arb(6).exp() * 4/alpha**2*(1-(1-(-alpha).exp()).log())
        assert unit_circle < arb(10)**14

        if d == 1:
            largest = 10**37
            hmax = arb(2)/1000
            # F(h)=Lambda(1+h). On this whole range |F(h)/h^4-C4|<1,
            # using |C2|<4e-77, C4>650, evenness, and |C_j|<128000.
            assert arb("4e-77")*largest**2 + 128000*hmax**2/(1-hmax**2) < 1
            h = arb(0, (hmax/2).upper()) + hmax/2
            decomplete = (h*alpha.log()).exp()/(1+h).gamma()
            assert arb(".985") < decomplete and decomplete < arb("1.015")
            # Interpolation, discarded Fourier terms, inner-root and final rounding.
            # For m>=2 these errors sum to <=(2*M+4*m+4)*2^-m.
            absolute = (2*circle+4*largest+4)*arb(2)**(-1000)
            relative = absolute*largest**4/(alpha*650)
            assert relative < arb("1e-20")
            lower = arb(".985")*(1-arb(1)/650)-relative
            upper = arb("1.015")*(1+arb(1)/650)+relative
            assert 15 < 16*lower/upper and 16*upper/lower < 17
            print("Proved 15 < B/A < 17 for every 1000 <= m <= 10^37.")
        else:
            # The auxiliaries give order r=0,2 and leading coefficient C>14,54.
            # For m>=10^16, |L(1+h)/h^r-C| <= M*h/(1-h), h<=2/m.
            r, lead = (0, 14) if d == 41 else (2, 54)
            threshold = 10**16
            hmax = arb(2)/threshold
            taylor = unit_circle*hmax/(1-hmax)
            # For m>=1000, m^(r+1)/2^m decreases since ((m+1)/m)^3 < 2.
            # Use threshold >= 2000 and evaluate the bound at 2000.
            assert (arb(1001)/1000)**3 < 2
            sampling = (2*circle+8)*2000**(r+1)/arb(2)**2000
            delta = (taylor+sampling)/lead
            assert (1+delta)/(1-delta) < arb(5)/4 and (1-delta)/(1+delta) > arb(3)/4
            print(f"Proved the rank-{r} window for twist {d} for every m >= 10^16.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", default="gp")
    parser.add_argument("--max-m", type=int, default=4)
    parser.add_argument("--verify-blocks", action="store_true", help="also run the interval certificates")
    args = parser.parse_args()
    if args.max_m < 2:
        parser.error("--max-m must be at least 2")
    if args.verify_blocks:
        verify_blocks(args.gp)
    curves = coefficients(args.gp, 16**args.max_m)
    for m in range(2, args.max_m+1):
        for d, r, (a, b) in zip((1,41,201), (4,0,2), integer_scores(m, curves)):
            hit = 4*abs(b-2**r*a) < 2**r*abs(a)
            ratio = str(Fraction(b, a)) if a else "undefined"
            print(f"m={m}, twist={d}, A={a}, B={b}, ratio={ratio}, rank-{r} window={hit}")


if __name__ == "__main__":
    main()

# Prime-complete numbers a power of two apart

Call an integer *prime-complete* if its distinct prime factors are a nonempty initial segment of the primes. Write N(x) for the least prime strictly greater than x. OEIS A396456 conjectures that just four primes occur twice as N(x) among prime-complete inputs, and none occurs three times. [OEIS A396456](https://oeis.org/A396456)

**Theorem.** Suppose x and y are prime-complete, x < y, and y − x is a power of two. Then (x,y) is a common multiple by a power of two, of exponent at least one, of exactly one of the following seven pairs:

    (1,2)  (1,3)  (1,9)  (2,3)  (3,4)  (8,9)  (15,16).

Conversely, every such pair has these properties. Among them, N(x) = N(y) holds exactly for (32,36), with common next prime 37.

## Classification

Every prime-complete number is even. One missing the prime 3 has no prime factor larger than 2, so it is a power of two. Since 3 cannot divide the difference of the two numbers, at least one of x and y is a power of two. If x is that power, factor the smaller power of two out of x and the difference y − x. The other factor in y is then of the form 2ᵐ + 1. If y is the power, then y exceeds the difference, and x has the form 2ᵇ(2ᵐ − 1) for b,m > 0.

**Plus case.** Suppose m > 0 and the odd factor 2ᵐ + 1 has a prime divisor at least 5. Completeness forces both 3 and 5 to divide it. The powers of 2 modulo 15 cycle through 1, 2, 4, 8 and never reach −1. Thus 2ᵐ + 1 is a power of 3, say 3ᵉ. For m ≥ 4 it equals 1 modulo 16. The order of 3 modulo 16 is four, hence 4 divides e. Then 3ᵉ equals 1 modulo 5, forcing 5 to divide 2ᵐ. For m below four the admissible exponents are 0, 1, 3, with m = 0 giving the even factor 2.

**Minus case.** Let M = 2ᵐ − 1. Schinzel proved that the largest prime factor of M is at least 2m + 1 for every m > 12. If 2ᵇM is prime-complete, every odd prime at most 2m + 1 divides M. Therefore the product of all primes up to 2m + 1 divides 2M. Writing θ(t) for the sum of the logarithms of the primes through t, we obtain θ(2m + 1) ≤ log(2M) < (m + 1)log 2. [Schinzel](https://doi.org/10.1017/S0305004100040561) · [Murata and Pomerance, introduction](https://math.dartmouth.edu/~carlp/PDF/murata4.pdf)

Dusart's Theorem 5.2 gives |θ(t) − t| < 1.2323 t/log t for t ≥ 2. At t = 2m + 1 ≥ 27 we have log t > 3, so θ(t) > t/2. But t/2 = m + 1/2 > (m + 1)log 2 for m > 12, since log 2 < 3/4. This contradiction leaves the exponents up to 12. Exponent zero gives zero. Exponents 1, 2, 4 give odd parts 1, 3, 15. The odd parts at exponents 3, 5, 7, 9, 11 miss 3 and exceed 1. Those at 6 and 10 miss 5 and have prime factors 7 and 11 respectively. At 8 the odd part 255 misses 7 and contains 17. At 12 the odd part 4095 misses 11 and contains 13. [Dusart, Theorem 5.2](https://arxiv.org/pdf/1002.0442)

Substitution of these exponents gives the seven pairs. Each is normalized by dividing out the highest common power of two, so the representation is unique. Direct inspection of the factors gives the converse.

## Which pairs share a next prime?

For each listed pair (u,v), 16u ≤ 15v. Dusart's Proposition 6.8 supplies, for x ≥ 396738, a prime p satisfying x < p ≤ x(1 + 1/(25 log² x)) < 16x/15. Consequently x < p ≤ y. For x below this threshold its common power-of-two factor 2ᵇ has b ≤ 18. The attached Lean certificate checks each of the seven forms for 1 ≤ b ≤ 18, exhibiting a separating prime in (x,y] for every pair except (32,36). The next prime after both 32 and 36 is 37. [Dusart, Proposition 6.8](https://arxiv.org/pdf/1002.0442)

## Formal scope

The accompanying reduction contains a Lean proof of the plus case, the normalization given the minus case, the finite prime certificates and the implication to the original conjecture. Its hypotheses H1 and H2 are the minus-case classification and the large prime interval bound proved above using published theorems. H3 is the remaining open claim that any pair sharing a next prime whose difference is not a power of two is (90,96), (480,486) or (4608,4620). The reduction then verifies all four examples and rules out triples from the disjointness of the pairs. The repository checker accepted this reduction with axioms propext, Classical.choice and Quot.sound.

## Independent census through 2⁶⁴ − 1

Both implementations enumerate exactly 2,537,665 prime-complete integers between 2 and 18,446,744,073,709,551,615 inclusive. Their shared next primes are as follows.

| Smaller input | Larger input | Next prime |
| ---: | ---: | ---: |
| 32 | 36 | 37 |
| 90 | 96 | 97 |
| 480 | 486 | 487 |
| 4608 | 4620 | 4621 |

There are no triples in this interval. The largest input is 18,446,735,034,327,600,000 and its next prime is 18,446,735,034,327,600,103. Checking consecutive inputs suffices because N(x) is nondecreasing.

The C++ program grows each initial prime support by positive exponents and uses overflow-checked multiplication for generation. Its primality test uses 128-bit modular products and the first twelve prime bases, which suffice throughout the unsigned 64-bit range. The Python program starts from each primorial and enumerates its smooth multipliers, then proves primality with FLINT for the next odd candidates. Each integer has a unique exact support and exponent vector. The primorial through 53 exceeds the bound. [Sorenson and Webster](https://arxiv.org/abs/1509.00864)

From this directory, with a C++17 compiler and Python with python-flint installed, run

```sh
c++ -O3 -std=c++17 census.cpp -o /tmp/prime-complete-census
/tmp/prime-complete-census 18446744073709551615
python verify.py 18446744073709551615
```

## A restriction on every further collision

**Corollary.** Across all positive integers, the four displayed pairs are exactly the prime-complete pairs sharing a next prime and satisfying 49198(y − x) ≥ x. In particular, if the smaller input divided by the gcd of the two inputs is at most 49198, the list is complete.

The census covers every collision with smaller input x < 2⁶⁴. Indeed, even the last enumerated input has its next prime below 2⁶⁴, and N is nondecreasing. If x ≥ 2⁶⁴ and x < y have the same next prime, Dusart's interval bound gives

    y < N(x) ≤ x + x/(25 log² x).

In that range 25 log² x ≥ 25(64 log 2)² > 49198. For an exact check of the numerical inequality, the first five terms of the positive series log 2 = 2 ∑ₖ₌₀^∞ 1/((2k+1)3²ᵏ⁺¹) give 4297606/6200145, and 25·64²·4297606² > 49198·6200145². Hence 49198(y − x) < x for any further collision. Each of the four known pairs satisfies the reverse inequality. Finally, gcd(x,y) divides y − x, so x/gcd(x,y) ≤ 49198 implies 49198(y − x) ≥ x. This corollary uses the independent exhaustive census and the published interval theorem. [Dusart, Proposition 6.8](https://arxiv.org/pdf/1002.0442)

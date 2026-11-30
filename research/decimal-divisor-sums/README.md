# Integral decimal divisor sums

Write ℓ(d) for the number of decimal digits of a positive integer and let S(n) be the sum of d/10^ℓ(d) over the positive divisors of n. Sudharsan Rajendiran conjectured that the only positive n for which S(n) is an integer is 16450, whose sum is 9. See [OEIS A276465](https://oeis.org/A276465) and the companion sequence of near misses [A276467](https://oeis.org/A276467).

The following results impose no upper limit on n.

* For every T, only finitely many solutions have at most T divisors. The proof gives an explicit computable bound and was checked in Lean.
* Every solution has at least two distinct prime factors. If the smallest is 2, the second is below 100. If the smallest is 3, the second is 5 or 7. If the smallest is 5, the second is below 100. No other smallest prime occurs. Lean checks these bounds, including for numbers with arbitrarily many prime factors.
* Among integers with at most 48 divisors, the only solution is 16450. An exact enumeration visited 1,084,980 prefixes and evaluated 3,299,883 candidates. A second implementation visited the same 1,084,980 prefixes and independently recovered the same unique solution.
* Among integers m p with 1 ≤ m ≤ 100,000,000 and p prime with p ∤ m, the only solution is 16450. Three choices of p give this number, namely 2, 7 and 47.
* Among integers m p^e with 1 ≤ m ≤ 1000, p prime, p ∤ m and e ≥ 1, the only solution is 16450. In particular, no prime power works.
* No solution has fewer than three distinct prime factors, even with unbounded primes and exponents. See the [two-prime exclusion](TWO-PRIMES.md).
* Every solution has at least four distinct prime factors below 10^19, of which at least three are below 10,000. The [three-prime proof and exhaustive computation](THREE-PRIMES.md) treat all exponents. The known solution 16450 attains the minimum of four. It is the unique solution whose prime factors all divide 16450, and no 7-smooth number is a solution.

Lean verifies the prime-power exclusion, the bounds on the two smallest primes and the finiteness theorem, as well as the numerator computation giving S(16450) = 9. The divisor census, the exclusions of two- and three-prime supports, and the two bounded-cofactor searches use external exact arithmetic. The remaining hypotheses of the Lean reduction are a divisor-count bound for the three surviving prime patterns and the finite classification for T = 48. The unrestricted conjecture remains open.

## Bounding successive prime factors

Suppose n = ab, b > 1, and S(n) is an integer. Let q be the smallest prime factor of b, L = ℓ(n), and h = ℓ(n/q). If d divides n but b does not divide d, then n/d shares a prime factor with b, so d ≤ n/q. Set U equal to the sum of d·10^(L−ℓ(d)) over those divisors d that are multiples of b. Every omitted term is divisible by 10^(L−h). The whole sum is divisible by 10^L. Hence 10^(L−h) divides U, and b divides U as well. When b is coprime to 10, their product divides U. The map d ↦ d/b embeds the retained divisors into the divisors of a. Consequently

    b·10^(L−h) ≤ U < τ(a)·10^L,
    b < τ(a)·10^h ≤ 10 τ(a) n/q.

Thus q < 10aτ(a). If b shares a prime factor with 10 then q ≤ 5. Removing q increases the divisor count of the accumulated product a strictly, and aq ≤ 10a³ since τ(a) ≤ a. Starting with a = 1, at most T such steps bring us to any solution with τ(n) ≤ T. Iterating x ↦ 10x³ exactly T times at 1 gives one explicit upper bound. The Lean file proves this for all T.

## Absolute bounds for the second prime

Write n = B p^e, where p is the smallest prime divisor and p does not divide B. Let q be the smallest prime dividing B. Take (p,H,E) to be (2,2,7), (3,1,3), (5,4,6), or (7,1,2). These are the four possibilities for p given by the first prime bound. Suppose q ≥ 10^H. A divisor missing some of B is at most n/q and hence contributes zero modulo 10^H at the scale 10^ℓ(n).

For e < E, retain all e+1 multiples of B and cancel B, which is coprime to 10. For e ≥ E, write u = B p^(e−E) and retain only the multiples of u. The omitted multiples of B are at most u ≤ n/10^H. Cancel u modulo 5^H for p = 2, modulo 2^H for p = 5, and modulo 10^H for p = 3 or 7. The same argument with B = 1 excludes large prime powers directly. Small exponents are checked by evaluating the exact integer numerator.

In each case the retained divisors have the form u, up, …, up^j. As u crosses a decade, each of these products gains one digit at a single rational threshold. The four Lean lemmas named `all_windows2`, `all_windows3`, `all_windows5`, and `all_windows7` exhaust those intervals and show a nonzero residue in every case. This proves q < 10^H, so p = 7 is impossible and p = 3 forces q = 5 or 7.

For p = 5 one can instead clear the denominator relative to B. The surviving residue modulo 25 then depends only on the seven terms indexed by powers 5^a with a ≤ 6. The Lean lemma `second_five_reflected` checks these windows and improves the second-prime bound to 100. The [full derivation](THREE-PRIMES.md) uses both choices of scale to bound the third prime.

## Census by divisor count

Take a prefix a consisting of whole prime powers, ordered by increasing prime, and write the remaining b as t·10^u with 1 ≤ t < 10. Here gcd(a,b) = 1. At the common scale 10^(u+W), W = ℓ(a)+1, the contribution of the divisors containing b has numerator bC, where

    C = Σ_{d|a} d·10^(W−ℓ(td)),       ℓ(x) = 1+floor(log10 x) for x ≥ 1.

The breakpoints of C are exactly among 10^ℓ(d)/d. The omitted divisors are at most n/q as above. For b coprime to 10 this implies u+W−ℓ(n/q) ≤ v₁₀(C), where v₁₀ counts trailing zeros. Combining this with 10^ℓ(n/q) ≤ 10n/q gives

    q ≤ 10 a t · 10^v₁₀(C) / 10^W.

Compute the maximum bound interval by interval, treating each right endpoint as excluded. For b sharing a factor with 10 use q ≤ 5. If b = q^e is the last block, a second test reduces the prime list. Put D = 10^ℓ(a) and A = D S(a). If S(aq^e) = z and q ∤ 10, clearing denominators and reducing modulo q gives q | zD−A. The integer z satisfies S(a) < z < (e+1)τ(a). This yields a finite list of prime factors of positive integers. Both exceptional primes 2 and 5 are retained. All final candidates are checked exactly. The case n = 1 has S(1) = 1/10.

## Unbounded prime and prime-power families

For a single additional prime p, invert the sum on each mantissa interval. With D = 10^ℓ(m), A = DS(m), W = ℓ(m)+1 and C as above, the equation for t is t = 10(zD−A)/C. Test every integer z between the exact endpoint values, including the lower endpoint and excluding the upper. A normalized prime mantissa has reduced numerator p and denominator a power of ten. Conversely any such rational in [1,10) gives that prime. These tests use integer arithmetic throughout.

For repeated prime factors let n = m p^e, with p ∤ m. Set t = n/10^(ℓ(n)−1) and write each divisor as n/(d p^j) with d | m and 0 ≤ j ≤ e. At scale 10^ℓ(n), its contribution after division by the unit p^e modulo M is

    (m/d) p^(−j) 10^g,    g = least nonnegative integer such that t 10^g ≥ d p^j.

Choose M = 5^H for p = 2, M = 2^H for p = 5, and M = 10^H otherwise. If ℓ(n) ≥ H, integrality forces the sum to vanish modulo M. Terms with d p^j ≥ 10^H vanish since t < 10. Once p^e ≥ 10^H all potentially contributing terms are present, independently of e. Compute the residue on each mantissa interval by exact rational comparisons. A depth H with no zero residue rules out all such exponents. The smaller exponents are checked directly. For each m the structural theorem bounds the primes by 10mτ(m). For 1 ≤ m ≤ 1000 every eligible pair obtained a certificate with H ≤ 19.

For m = 1 the only possible primes are 2, 3, 5, 7. The following residue sets also give short certificates for the infinite tails of these four families.

| p | H | M | First exponent covered | All possible residues modulo M |
|---|---|---|---|---|
| 2 | 2 | 25 | 7 | 1, 8, 9, 10, 14, 16, 18 |
| 3 | 1 | 10 | 3 | 1, 7, 8 |
| 5 | 4 | 16 | 6 | 1, 3, 7, 8, 9, 12 |
| 7 | 1 | 10 | 2 | 1, 4 |

## Reproduce

Run from this directory. The Python programs use python-flint for factorization and primality. The C++ program requires a compiler supporting unsigned 128-bit integers.

```sh
uv run --with python-flint python classify.py 48
uv run --with python-flint python crosscheck.py 48
uv run --with python-flint python verify.py 16
uv run --with python-flint python powers.py 1000 24
c++ -O3 -std=c++17 sweep.cpp -o sweep
./sweep 1 100000000
```

The primary census updates C at successive endpoints. The second computes the contribution of each divisor afresh at a right limit and accumulates S(aq^e) one exponent at a time. The slower verifier uses just the coarse Lean prime bound and refactors each integer. The prime sweep and the prime-power residue search use different parametrizations and cover overlapping families.

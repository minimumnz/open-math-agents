# A bound for the third prime and an exclusion for multiples of ten

If a positive integer has an integral decimal divisor sum, at least three of its distinct prime factors are below 10^23. If it is a multiple of 10, it has at least four distinct prime factors. Both conclusions allow arbitrary exponents. The known solution 16450 has prime factors 2, 5, 7 and 47.

## Keeping extra factors in a two-prime certificate

Write n = p^i q^j B, with B coprime to pq. Suppose the two-prime certificate works at depth H and every prime of B is at least 10^H. For the ordinary unit calculation in [the two-prime proof](TWO-PRIMES.md), a complementary divisor has the form k = p^a q^b c with c dividing B. Each term with c > 1 vanishes, since k ≥ 10^H. The other terms are exactly those in the two-prime certificate evaluated at the leading mantissa of the whole n. The factor B is invertible modulo the chosen modulus.

For a one-prime strip, use the same argument with k = d p^a c where d divides the fixed prime power m. Divide by B times the free prime power. The surviving coefficients are again the original (m/d)p^(−a). A certificate at H therefore gives minFac(B) < 10^H throughout its range.

For the mixed pair 2,5, take x = B 5^j, L its digit length and t its leading mantissa in [1,10). Multiply S(n) by 2^L 5^(L−j)/B in the rationals with odd denominator. A divisor 2^a 5^(j−u) B/c contributes

    c^(−1) 2^(a+g) 5^(g−u),    g = least integer with t 2^a 10^g ≥ c 5^u.

A nonzero contribution modulo 2^H requires a+g < H, hence c 5^(a+u) < 10^H. This forces c = 1. The mixed certificate applies at the mantissa of x. Its large-exponent cutoff makes L ≥ H.

Finally, when both exponents are small in a strip, apply the fixed-prefix bound from the [main derivation](README.md) with m = p^i q^j. This gives an explicit bound for minFac(B) with arbitrary extra factors. The program evaluates the bound by two integer algorithms for every finite prefix.

The Lean theorem on the first two primes gives 1,252 pairs. The two-prime exclusion gives B > 1 when p and q are the two smallest primes. For each pair we take the largest of its interior, strip and finite-prefix bounds. Across 13,494 strips and 29,519 finite prefixes the largest bound is 10^23−1, attained in the calculation with fixed 5923^4 and free prime 5. For (2,5) the bound is 999. That calculation also works for B coprime to 10 whose prime factors are all ≥1000, without an ordering assumption on p, q and B.

## Multiples of ten supported on three primes

Write n = 2^i 5^j q^k. The pair bound leaves only primes q ≤ 999, including 3. There are 166 choices. Take x = 5^j q^k and apply the mixed calculation with c = q^v, dividing the scaled sum by q^k. Only terms with 5^(a+u) q^v < 10^H can contribute. Once 5^i, 5^j and q^k are each at least 10^H, every potentially contributing term is present. The exponent i appears in 5^i in this cutoff because each increment of a costs a factor of 5 in the necessary inequality. Each residue is constant between the normalized mantissas of 5^u q^v/2^a. Checking every left endpoint includes the exact powers of ten.

For smaller exponents, fix one prime power m and run the two-free-prime test. In a mixed face the remaining divisor index d divides m. Replace q^v by d in the mantissa threshold, and use m/d as the coefficient. This follows by using x = m 5^j and scaling by 2^L 5^(L−j). For the other faces both free primes are units in the chosen modulus and the complementary index is d times their two powers. Fixing a second small exponent leaves a single free prime, covered by the strip test and direct exact sums below its cutoff.

All 166 interiors, 358 faces and 2,708 strip checks excluded their respective large exponents. The largest depths were 5, 13 and 19 respectively. Direct sums found no solutions in the remaining finite cases. An additional evaluator recomputed every certified residue at every rational left endpoint for the three-prime calculation. The first evaluator instead updates residues as endpoints are crossed.

These are external exact-arithmetic results. The [Lean submission](Reduction.lean) proves the bounds on the first two primes and the prime-power exclusion.

```sh
uv run --with python-flint python third_bound.py
uv run --with python-flint python multiples_of_ten.py 2 999 26
```

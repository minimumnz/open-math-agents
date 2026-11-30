# Excluding all integers with at most two distinct prime factors

No positive integer supported on at most two primes has an integral decimal divisor sum. Both primes and both exponents are unrestricted at the outset. This is a finite-certificate computation with the exact modular tests below. The general least-prime bound is also proved in Lean in this directory.

The preceding prime-power calculation handles one prime, and S(1) = 1/10. Write n = p^i q^j with p < q and i,j ≥ 1. The least-prime bound with initial product 1 gives p ∈ {2,3,5,7}.

## Bounding the other prime independently of both exponents

For each p, the prime-power certificate excludes every leading mantissa at a depth H, with H = 2,1,4,1 for p = 2,3,5,7 respectively. Set E to the least integer with p^E ≥ 10^H. Suppose q ≥ 10^H and i ≥ E. In the top H decimal places, no complementary divisor k = n/d containing q contributes, since k ≥ 10^H. All potentially contributing powers of p are present. After dividing out the unit n modulo the prime-power certificate's modulus, the residue is precisely the one already excluded, evaluated at the leading mantissa of n. For i < E, apply the interval bound for the prefix p^i given in the main README. This gives the following complete ranges.

| p | E | q at most | Bounds at i = 1,…,E−1 |
|---|---|---|---|
| 2 | 7 | 99 | 9, 9, 9, 99, 99, 99 |
| 3 | 3 | 9 | 9, 9 |
| 5 | 6 | 9999 | 9, 99, 999, 999, 9999 |
| 7 | 2 | 9 | 9 |

These ranges contain 1,252 ordered prime pairs with p < q.

## The case where a decimal prime is available as a modulus

For each pair other than (2,5), take M = 10^H if both primes are coprime to 10, M = 5^H if p = 2, and M = 2^H if one prime is 5. Write t for the normalized mantissa of n and L for its digit length. After clearing the decimal denominator and dividing by n, a complementary divisor k contributes 10^g/k modulo M, where g is the least nonnegative integer with t·10^g ≥ k. Only k = p^a q^b < 10^H can contribute. Once p^i and q^j are both at least 10^H, the list is independent of i,j. Its residue depends only on the interval containing t, with changes possible only at normalized mantissas of the finitely many k.

## The pair (2,5)

Write x = 5^j, L = ℓ(x), t = x/10^(L−1). Multiply S(2^i5^j) by 2^L 5^(L−j), working in the rationals with odd denominator modulo 2^H. If L ≥ H, an integral original sum must give zero. For d = 2^a 5^(j−u), its contribution is 2^(a+g)5^(g−u), where g = L−ℓ(d) is the least integer such that t·2^a·10^g ≥ 5^u. One always has a+g ≥ 0 since multiplication by 2 increases the number of digits by at most one. A nonzero contribution requires a+g ≤ H−1, which implies

    5^(a+u) ≤ t·10^(H−1) < 10^H.

If i and j are at least the least K with 5^K ≥ 10^H, this finite triangle of pairs (a,u) is available in its entirety. Its residue changes only at normalized mantissas of 5^u/2^a. Each exponent outside this triangle contributes zero, including those beyond the upper edge of the original finite divisor set.

## Exhaustion and checks

For each prime pair the program finds a depth H for which no mantissa gives zero, ruling out the full range with both exponents beyond the corresponding cutoffs. The maximum depth was 20. Every remaining exponent pair has at least one coordinate smaller than its cutoff. For each fixed small coordinate, the single-prime-power test in the main README checks every value of the unrestricted coordinate. These 13,494 one-dimensional checks required depth at most 23, and none gave a solution.

The primary code accumulates changes as the mantissa crosses each breakpoint. The verification script recomputes every term directly at each left endpoint for all 1,252 prime-pair certificates with both exponents large. Both use rational comparisons and modular integers.

```sh
uv run --with python-flint python two_primes.py
uv run --with python-flint python check_corners.py
```

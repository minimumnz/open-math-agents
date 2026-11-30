# Every solution has at least four distinct prime factors

Let S(n) be the sum of d/10^ℓ(d) over positive divisors d of n, where ℓ denotes decimal digit length. Every positive n with integral S(n) has at least four distinct prime factors. Its second prime is below 100, its third is below 10,000, and its fourth is below 10^19. In particular the known solution 16450 = 2·5²·7·47 attains the minimum possible number of distinct prime factors. No size or exponent bound on the input is assumed.

Lean verifies the second-prime bound. The bounds on the third and fourth primes and the complete exclusion of three-prime supports use the external exact-arithmetic calculations below.

## Two ways to clear the decimal denominator

Assume that the prime factors under consideration include exactly one of 2 and 5. Denote it by p, put b = 10/p, and write n = p^e x with gcd(p,x) = 1. For a positive rational y let T(y) be its normalized decimal mantissa in [1,10). Fix a positive depth H.

* At the scale 10^ℓ(n), divide by n modulo b^H. A divisor with complementary index k contributes k^(−1)10^g, where g is the least integer with T(n)10^g ≥ k. Only k < 10^H can contribute. If ℓ(n) ≥ H, integrality forces the residue to vanish. If n is coprime to 10, the same calculation works modulo 10^H.
* At the scale 10^ℓ(x), divide by x modulo p^H in the rationals with denominator coprime to p. For the divisor p^a x/k with k dividing x, set g = ℓ(x)−ℓ(p^a x/k). It is the least integer with T(x)p^a 10^g ≥ k. Its contribution is k^(−1)p^(a+g)b^g. Here a+g ≥ 0 since p^a x/k ≤ 10^a x. A nonzero residue requires a+g < H, which implies k b^a ≤ T(x)10^(H−1) < 10^H. If ℓ(x) ≥ H, integrality forces the residue to vanish.

Each sum changes only at the normalized rational thresholds of its indices (k and k/p^a respectively). The value at each threshold belongs to the interval on its right. One program updates the residue as it crosses a threshold, and a second evaluates the defining sum anew at every left endpoint. All comparisons use integers or exact fractions.

For a fixed e, both necessary conditions refer to the same integer. If t = T(x), the first mantissa is T(p^e t). We intersect the zero sets by testing the union of the second set of breakpoints and the first set pulled back by t ↦ T(p^e t). For a range of large e we require one whole zero set to be empty before using these windows to exclude it.

## Bounding primes before enumerating them

Suppose a prime or prime pair is fixed, and every prime factor in the remaining part B is at least 10^H. Its only contributing complementary divisor at depth H is 1, by either of the inequalities above. Both windows therefore have exactly the same terms as for the fixed primes, evaluated at the mantissas of the entire n or of n/p^e. The size assumption on B guarantees the required digit lengths whenever B > 1. This argument allows any number of later factors and any powers.

For p = 5 alone, the second window at H = 2 excludes every exponent. Powers with a ≥ 7 have 2^a ≥ 100. This leaves a = 0,…,min(e,6) and seven prefix sums to test. The [Lean proof](Reduction.lean) verifies each possible mantissa and removes the large prime factors algebraically. Thus, if the smallest prime is 5, the next prime is below 100. The earlier Lean bound already gave the same upper bound when the smallest prime is 2, and gave second prime 5 or 7 when the smallest is 3.

For a pair consisting of p = 2 or 5 and another prime q other than 2 and 5, permitted exponents split into finitely many classes at each H. For q the cutoff is the least j with q^j ≥ 10^H. For p use the least i with min(p,b)^i ≥ 10^H, which covers both directions. All exponents at or above a cutoff give the same term list. The table gives sufficient depths certified for every such class. The bound on any additional least prime is 10^H−1.

| Depth H | Other prime q, for either p = 2 or p = 5 |
|---|---|
| 1 | 7 |
| 2 | 11, 13, 19, 23, 29, 31, 37, 41, 43, 47, 53, 67, 73, 83, 97 |
| 3 | 17, 59, 61, 71, 79 |
| 4 | 3, 89 |

For (2,5) and (3,7), the earlier [third-prime calculation](THIRD-PRIME.md) gives a bound of 999. This accounts for every possible pair of least primes and gives the universal strict bound 10,000 on the third prime.

## Exhausting the exponents

The [multiples-of-ten calculation](THIRD-PRIME.md) covers the 166 possible triples containing both 2 and 5. Another 6,874 triples omit at least one decimal prime. The latter comprise the pairs in the table with a larger third prime, together with the (3,7) cases. For a pair (5,3) the third prime exceeds 5. For a pair (5,q) with q > 5 it exceeds q. These rules make the groups disjoint.

For each triple, start with all three exponents in [1,∞). At increasing depth split each unconstrained exponent at the new cutoff, retaining one class for all exponents above it. A branch ends in one of three ways.

1. When all exponents are fixed, evaluate S exactly by clearing its decimal denominator.
2. When no mantissa can give the required zero residues, discard the class. The size test uses the smallest possible n or x in that class.
3. When only one prime varies, the [single-prime strip calculation](README.md) can instead exclude its entire infinite tail and test the remaining finitely many exponents directly.

The tally for these 6,874 triples is 52,672 finite classes, 273,051 classes excluded by windows, and 13 single-prime strips. Every branch terminated and none had an integral sum. The three-prime result uses all 7,040 possible prime supports, including the earlier multiples of ten.

## Bounding the fourth prime

A completed three-prime calculation also bounds the least prime in any further factor B. A window that excludes every eligible mantissa at depth H excludes the same class when every prime in B is at least 10^H. Pulling back a mantissa threshold is still valid because both reference numbers acquire the common factor B. The same applies to the mixed (2,5) test, where an additional complementary divisor c can contribute only when c times the original size index is below 10^H.

At each finite leaf m the [prime-gap theorem](Reduction.lean) gives minFac(B) ≤ 10mτ(m). For large values, the program also computes the sharper fixed-prefix bound from the main README using both the sweep and direct endpoint algorithms. For a strip it takes the maximum over the tail cutoff and every finite exponent below it. The largest resulting upper bound among triples omitting a decimal prime is 889,999,999,999,999,999. The mixed calculation gives 9,999,999,999,999,999,999. Hence the fourth distinct prime is strictly below 10^19, even when further primes divide the solution.

## Four primes in the support of the known solution

The same method determines every solution of the form 2^i 5^j 7^k 47^l. Apply the reflected window separately with p = 2 and p = 5. Writing x₂ = n/2^i and x₅ = n/5^j, the exact ratio x₅/x₂ = 2^i/5^j aligns their mantissas when i and j are fixed. Both tests only need the free exponents up to their respective depth cutoffs. The two residue implementations agree at every visited window.

The support {2,5,7,47} gave 305 excluded classes and 115 direct finite evaluations. Only 16450 survived. The support {2,3,5,7} gave 203 excluded classes and 136 direct evaluations, with no solution. Since every smaller support is already excluded, 16450 is the only solution whose prime factors all divide 16450, and no positive 7-smooth integer is a solution.

There is also no other solution of the form 16450·r^e with r prime and e ≥ 1. A prime r dividing 16450 was already covered by the fixed-support computation. For any new prime the fixed-prefix bound with m = 16450 gives r ≤ 174,999. All 15,912 eligible primes received a strip certificate, each of depth at most 6, and no small exponent had integral sum.

## Reproduction

Run these commands from this directory with python-flint installed. The first prints the two-prime depth table. The second checks all triples omitting at least one decimal prime. The third checks the triples containing both.

```sh
uv run --with python-flint python three_prime_bounds.py
uv run --with python-flint python three_primes.py
uv run --with python-flint python multiples_of_ten.py 2 999 26
uv run --with python-flint python known_support.py
```

An alternative decomposition into interiors, faces and strips is available in `unit_triples.py`. For example, `uv run --with python-flint python unit_triples.py 3 7` verifies all 164 triples whose two least primes are 3 and 7.

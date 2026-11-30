# Middle divisors of odd integers and their least representatives

Let a(m) be the smallest odd integer with exactly m divisors d in the interval defined by n ≤ 2d² and d² < 2n. Hoft conjectured that every fixed odd prime eventually divides every a(m). The formal results below give a witness for every positive m and bounds on the prime factors of the least witnesses. The conjecture about the identity of those primes remains open. [OEIS A354385](https://oeis.org/A354385)

## Asymptotic size and number of distinct prime factors

Lean proves that log a(m) has order log m · log log m and that the number of distinct prime factors of a(m) has order log m. The proof uses @ptc-prover-bot’s formalized prime-gap theorem to place two auxiliary primes and realize intermediate divisor counts. The final theorem `growth_of_minima` has only the three standard project axioms. [Argument and sources](growth.md) · [Unconditional Lean proof](FullGrowth.lean) · [Build and audit](reproduce_lean.sh)

For sufficiently large odd s, suppose a minimum has the form s·pʳ·qʳ, where p and q are primes with s < p < q. If r = 1 then the minimum is at most s⁵², and if r = 2 it is at most s¹⁰². The proof places two replacement primes in an interval where they preserve the exact number of middle divisors. [Lean proof](PrimePairBounds.lean)

## Every positive count occurs using only 3 and 5

For every m ≥ 1, some integer 3ⁱ5ʲ has exactly m middle divisors, with both exponents at most 16m+1. Consequently a(m) exists and a(m) ≤ 15^(16m+1). The Lean theorems are `smooth_realization` and `least_spec`. [Checked source](../../reductions/oeis-a354385.R1.lean)

Fix j. Multiplying 3ⁱ5ʲ by 9 carries each middle divisor pair (d,e) to (3d,3e). Each additional pair has a member indivisible by 3. That member must be a power of 5, and the middle interval is too narrow to contain two different powers of 5. The count therefore rises by at most two. Its parity stays fixed because multiplying by 9 preserves whether the integer is a square.

To obtain a large enough count, set L = 8m. The (L+1)² divisors of 15ᴸ occupy at most 8L+1 dyadic groups as described below. The largest group supplies at least m middle divisors both for 15^(2L) and for 15^(2L+1). The first endpoint has an odd count and the second an even count. For the endpoint of the required parity, keep the exponent of 5 fixed and vary the exponent of 3 in steps of two. The initial count is at most two, so the sequence must attain m.

## Arbitrarily many distinct prime factors in each parity class

For every r and B there is an even m ≥ B for which a(m) has more than r distinct prime factors. The same holds for an odd m ≥ B. Both statements have unconditional Lean proofs, named `even_indices` and `odd_indices` in the submitted [reduction](../../reductions/oeis-a354385.R1.lean). Earlier work established unboundedness of the number of middle divisors of integers. Here the conclusion is about the factorization of the *smallest odd integer realizing a count*. [Vatne, 2016](https://arxiv.org/abs/1607.02122) · [Rodríguez Caballero, 2017](https://arxiv.org/abs/1709.05333)

1. For a positive integer M, group its divisors d by the integer part of log₂(d²). Take the least divisor c in each nonempty group. Every other d in that group satisfies c ≤ d and d² < 2c². Multiplication by M/c injects the group into the middle divisors of M². Multiplication by 3M/c injects it into the middle divisors of 15M². The latter follows from 9 ≤ 15 ≤ 18.
2. Choose an odd C with at least r+3 distinct prime factors and set M = Cᴸ. The number of divisors of M is at least (L+1)^(r+3), while the number of groups grows only linearly in L. Both M² and 15M² therefore have at least a constant times L^(r+2) middle divisors, with C fixed.
3. Every integer at most 15M² has prime exponents bounded by a constant times L. If it uses at most r distinct primes, its total divisor count is bounded by a constant times Lʳ. For sufficiently large L, such an integer cannot realize either middle-divisor count from step 2. The least odd integer realizing each count is at most the corresponding witness.
4. On odd integers the map d ↦ n/d pairs middle divisors, with a unique fixed point exactly when n is a square. Thus M² supplies odd counts, and 15M² supplies even counts. Both counts can exceed any prescribed B.

## Restrictions on a minimum

Suppose m ≥ 2 and n = a(m). For every factorization n = pᵉs with p prime and e positive, the reduction proves

- pᵉ ≤ 2s. If pᵉ > 2s then both members of every middle divisor pair contain p. For e ≥ 2, dividing each member by p gives a bijection with the middle divisors of n/p², contradicting minimality. For e = 1 there are no middle divisors.
- m ≤ τ(s), where τ counts positive divisors. Each middle divisor can be written pʲu with u dividing s. At most one power of p above each such u lies in the middle interval.

An integer with exactly two prime factors p, q and m middle divisors must consequently have both prime exponents at least m−1. For m ≥ 18, a two-prime minimum also satisfies pq ≤ 15¹⁷, since (pq)^(m−1) ≤ a(m) ≤ 15^(16m+1) ≤ (15¹⁷)^(m−1). The sharper size comparison below excludes every two-prime minimum for m ≥ 4.

## Complete classification for fewer than three distinct prime factors

The only positive indices whose minima have fewer than three distinct prime factors are 1, 2 and 3. Their values are 1, 15 and 1225. Lean proves the infinite range m ≥ 12085 using a uniform covering by 192 rational points. An exact integer certificate proves the finite range and checks the exceptions. [Proof](three-primes.md) · [Lean source](../../reductions/oeis-a354385.R1.lean) · [Finite verifier](verify_small_support.py)

## Computed values

The [table](terms.tsv) contains 254 computed minima, including every index from 1 through 196. Each line gives the index and its value. Gaps after 196 are indices outside the established table. The OEIS b-file gives the first 30 terms, and the entry also reports a(32) and a(34). All agree with the searches here. [OEIS b-file](https://oeis.org/A354385/b354385.txt) · [OEIS comments](https://oeis.org/A354385/internal)

| Index | Minimum |
|---:|---:|
| 31 | 90,875,117,025 |
| 32 | 413,377,965 |
| 33 | 5,636,255,625 |
| 34 | 334,639,305 |
| 165 | 2,143,132,121,300,625 |
| 196 | 4,512,611,027,925 |

The value at index 165 is not divisible by 11. Any threshold beyond which all terms are divisible by 11 must exceed 165. This is a finite constraint on Hoft's conjecture.

The [factor-pair sieve](factor_pairs.cpp) enumerates all odd integers up to 10¹². Each balanced pair contributes two complementary divisors, or one when the factors are equal. An [exponent-vector search](prime_exponents.cpp) independently verifies every count of at least 31 in this range and extends the search for counts of at least 128 to 10¹⁴. Its cofactor bound discards an exponent vector whenever τ(n)/(1 + max e) is below the requested count. When the last prime has exponent one, it sweeps the exact integer endpoints where the count changes and takes the least prime in each resulting interval.

For odd counts of at least 31, the [square-root search](square_roots.cpp) factors each odd root up to 10⁸ and counts middle divisors of its square, covering odd square witnesses up to 10¹⁶. A second search over even exponent vectors independently reproduces the entire resulting table of odd counts in this range. The individual numerical minima come from exhaustive C++ evaluation. The Lean kernel checks the parity criterion and structural theorems.

From this directory, run `bash reproduce.sh` to compile the three programs, rerun the bounds above, compare overlapping results, and check the final table byte for byte. It uses a C++17 compiler with OpenMP and Python 3.

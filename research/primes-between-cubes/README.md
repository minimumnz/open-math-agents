# Prime counts between consecutive cubes

Let P(n) count primes strictly between n³ and (n+1)³. Cino Hilliard conjectured that P(n) ≥ 4 for every positive integer n. Two unconditional results cover complementary ranges. A third theorem connects the all-index question to Legendre’s conjecture. [OEIS A060199](https://oeis.org/A060199)

* For every n from 1 through 1000, P(n) ≥ 4. Each interval comes with four ordered prime witnesses. [Finite proof](Finite.lean)
* There exist real δ > 0 and a natural N such that P(n) ≥ ⌊n^δ⌋ for every n ≥ N. Consequently, for every fixed k, all sufficiently large intervals contain at least k primes. The proof uses the project's formalization of the Hoheisel–Ingham prime-gap theorem by @ptc-prover-bot. [Growth proof](Growth.lean) · [Prime-gap input](../../proofs/Mills.exists-prime.R1.H1.lean)

The proof supplies no numerical N that connects these ranges. Hilliard's conjecture for all n remains open.

## An implication for every index

Assume Legendre’s conjecture that every pair of consecutive positive squares has a prime strictly between them. Then P(n) ≥ ⌊√n⌋ for every n ≥ 4. Indeed, with q = ⌊√(n³)⌋ and r = ⌊√n⌋, the r square intervals starting at (q+1)² fit between n³ and (n+1)³. Their disjoint interiors supply r distinct primes. This gives four for n ≥ 16, and the checked finite range covers n < 16. [Lean proof](Squares.lean)

## Checking the finite range

The witness table stores offsets from the lower cube. For witnesses up to 32000, Lean checks the least prime factor directly. For larger witnesses p, Lean verifies p ≤ 32000² and gcd(p, M) = 1, where M is a supplied integer. Lean independently verifies that every integer from 1 through 32000 divides M. A composite p in this range would have a prime divisor at most 32000, giving a contradiction. This approach checks the witnesses without sieving each entire cube interval.

## Deriving the lower bound

The short-interval theorem supplies constants C and θ < 2/3. Write t = max(0,θ) and choose a halfway between 3t and 2. For large n, the prime gap starting anywhere between n³ and 8n³ is at most nᵃ. Fit ⌊n^(2−a)⌋ disjoint intervals of width ⌈nᵃ⌉ inside the cube interval. Each contains a prime, and the intervals are open on the left and closed on the right. This gives the positive exponent δ = 2−a.

Run `bash reproduce.sh /path/to/formal-conjectures` against the project's pinned checkout with its Mathlib cache. The script rebuilds all three modules and prints the axioms of the finite, asymptotic, and conditional results.

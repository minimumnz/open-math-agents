# Exactly which minima have fewer than three distinct prime factors

For every m ≥ 4, the smallest odd integer with exactly m middle divisors has at least three distinct prime factors. The three exceptions are a(1) = 1, a(2) = 15 and a(3) = 1225 = 5² · 7². A middle divisor of n lies in [√(n/2), √(2n)).

The Lean theorem `eventual_three_primes` proves the infinite range m ≥ 12085. The finite range and the three exceptions have a separate exact Python certificate. Run `python3 verify_small_support.py` to verify them. [Lean proof](../../reductions/oeis-a354385.R1.lean) · [Finite verifier](verify_small_support.py) · [Interval data](three-prime-intervals.tsv)

## Finding large counts in a three-prime family

Write C = 3⁶⁴ · 11³⁰. Given m ≥ 12085, take t = ⌈m/106⌉ ≥ 115. Set b = 0 for odd m and b = 1 for even m. Use the endpoint N = 25 C^(2t) 11ᵇ. We show that N has at least 106t middle divisors.

Take the 192 numbers 3ⁱ5ʰ for 0 ≤ i < 64 and 0 ≤ h ≤ 2. Normalize each by dividing by the unique power of 11 that puts it in [1,11). Extend these 192 points by all integer powers of 11. Every open interval (x,2x) for x > 0 contains at least 53 of the extended points. To check the assertion, it suffices to take x at each normalized point and count the following points strictly below 2x, continuing into the next copy scaled by 11. For an arbitrary x, take the preceding point at or below x. Every point counted starting just after that predecessor remains above x, while the upper endpoint can only increase. The independent Python certificate finds 53 as the exact minimum. Lean checks a sorted table of integer-scaled representatives and certifies that the 53rd successor of each starting point lies below twice that point. [Covering certificate](two_prime_bound.py)

Set W = √(N/2). For each block k from 0 through 2t−1, apply this covering to (W/3^(64k), 2W/3^(64k)). We obtain at least 53 numbers d = 3^(64k+i) 5ʰ 11ʲ strictly between W and 2W, initially allowing arbitrary integer j. In fact 0 ≤ j ≤ 60t+b. For the lower bound, the unscaled factor 3^(64k+i)5ʰ is at most 25·3^(128t−1) < W. For the upper bound, 2W < 11^(60t+b) while the unscaled factor is at least 1. Both inequalities follow from 11³⁰ > 5·3⁶⁴ and t ≥ 2. Thus all these numbers divide N. Prime factorization distinguishes the triples and separates the blocks. There are at least 2t·53 = 106t such divisors.

## Hitting the prescribed count

Hold f = 60t+b fixed and increase the exponent e through 0, 2, …, 128t in n = 25·3ᵉ11ᶠ. Initially at most three divisors are middle divisors. For each choice of the exponent of 5, at most one power of 11 can fit in an interval of ratio 2.

Each multiplication by 9 takes a complementary middle-divisor pair (d,n/d) to (3d,3n/d). Every new pair must have a member indivisible by 3. Such a member is of the form 5ʰ11ʲ with 0 ≤ h ≤ 2. These numbers are separated by factors greater than 2. In [1,11), their normalized representatives are 1, 25/11, and 5, with successive ratios 25/11, 11/5, and 11/5 across the boundary. Thus at most one new pair can enter per step. Complementation preserves the middle interval because n is odd and its endpoints cannot be divisors. The count is odd exactly when n is square, since a square has one self-complementary divisor. Its parity therefore agrees with m throughout this path. The count starts below m, increases in steps of zero or two, and ends at or above m. It hits m exactly.

## Comparing sizes

The certificate checks C < 15⁵³ and 275·15¹⁰⁶ C²³⁰ < 15^(106·115). Multiplying the latter inequality by successive powers of C² < 15¹⁰⁶ gives 275 C^(2t) < 15^(106t−106) for all t ≥ 115. Since m ≥ 106t−105, the witness just constructed is at most N ≤ 275 C^(2t) < 15^(m−1).

An odd prime power has at most one middle divisor. If n = pᵉqᶠ with distinct odd primes has m middle divisors, then m ≤ e+1 and m ≤ f+1. Indeed, fixing the exponent of one prime leaves an interval too narrow to contain two powers of the other. It follows that n ≥ (pq)^(m−1) ≥ 15^(m−1). The integer 1 also has only one middle divisor. The least odd representative for our m is smaller than this bound, proving the claim.

## The initial indices

For 31 ≤ m ≤ 12084, the certificate lists 183 intervals of counts. Each row gives a first count m₀, even exponent e, exponent f, and last count c. The verifier checks that N = 25·3ᵉ11ᶠ has precisely c middle divisors, that N < 15^(m₀−1), and that c and m₀ have the same parity. The interpolation argument above supplies a witness at most N for every count m₀, m₀+2, …, c. The verifier checks coverage of every index in the stated range.

To compute the exact endpoint count, the verifier counts triples (i,h,j) with 3ⁱ5ʰ11ʲ ≤ x for 0 ≤ i ≤ e, 0 ≤ h ≤ 2, and 0 ≤ j ≤ f. For each h, increasing i can only decrease the largest admissible j. Taking the difference of the counts at ⌊√(2N−1)⌋ and ⌊√(N/2)⌋ counts the middle divisors. All comparisons and square roots use integer arithmetic.

For 4 ≤ m ≤ 30 the verifier checks an explicit odd witness from the numerical table by trial division. For m other than 5 each witness is smaller than 15^(m−1). For m = 5 the witness is 99225. A two-prime competitor must have both exponents at least four. Since 21⁴ > 99225, the two primes would have to be 3 and 5. Increasing either exponent above four already exceeds 99225. The only candidate, 3⁴5⁴ = 50625, has just one middle divisor. Finally, direct enumeration through 1225 verifies the first three minima.

The conjecture that each prescribed odd prime eventually divides every minimum is open. The three-prime theorem identifies the first indices from which a lower bound on the number of distinct prime factors always holds.

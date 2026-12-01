# Integer scores for weak BSD

For a rational elliptic curve, let D be the order of E(ℚ)/2E(ℚ), and T the order of its rational two-torsion. From the first 16^m Euler coefficients, compute two integers A and B using BSDRankSampling.score with c = 1 and 2 respectively.

Given an entire Hasse–Weil continuation, Lean proves that weak BSD for the curve is equivalent to the inequality

    4 |T B − D A| < D |A|

holding at arbitrarily large integer indices m. The ratio B/A tends to two to the power of the analytic rank. The proof extrapolates the L-series from its half-plane of absolute convergence and bounds the errors from truncation and integer rounding. The two-descent identity gives D/T = 2^rank.

For the congruent number curves y² = x³ − N²x with squarefree natural N, Lean proves the equivalence without a continuation hypothesis. This uses the separately verified CM continuation below. For D = ±1, ±2, ±4, ±8 the inequality itself recurs for each untwisted model y² = x³ − Dx, by the established weak BSD theorem for those eight models. The arithmetic recurrence for general curves remains open.

## General curves

Over any number field a finite product of local Euler denominators has no zeros in Re(s) > 1/2. If two curves have the same local polynomials outside a finite set, an explicit ratio of these finite products transfers a meromorphic Hasse–Weil continuation and preserves its order throughout that half-plane. In particular, curves with the same rational-point rank satisfy weak BSD together. Over the rationals it suffices to compare point counts at all sufficiently large good primes. For every integral marked two-isogeny pair, the uniform finite-field character sum proves the required equality. The rational two-isogeny result below removes the need to supply either rank. [Finite Euler factors](BSDFiniteEuler.lean). [Good-prime comparison](BSDGoodTraces.lean).

For every rational elliptic curve with a specified nonidentity rational point of order two, weak BSD is equivalent on the curve and its degree-two quotient. Moving the point to the origin gives the model y²=x(x²+ax+b). Its partner is y²=x(x²−2ax+a²−4b). On an infinite group of rational points, the proof checks that the explicit map preserves addition and has finite kernel. Applying the dual map gives equality of ranks, including the finite-group cases. The result applies at every rank. [Rational isogeny map and rank](BSDTwoIsogenyMap.lean). [Arbitrary starting models](BSDMarkedPartners.lean).

For Cₙ given by y²=x³−N²x, the rational points at x=0, N and −N give the partners y²=x³+4N²x and y²=x³±6Nx²+N²x. Applying the transfer to the ten verified values N=3, 5, 6, 7, 11, 19, 43, 59, 67 and 83 proves weak BSD for the thirty displayed partner models. Each triple belongs to its starting curve’s isogeny class. [Proof for the thirty models](BSDMarkedPartners.lean).

Every nonsingular rational Weierstrass equation admits a rational change to a short integral model y²=x³+Ax+B in which no prime p simultaneously satisfies p⁴ | A and p⁶ | B. The primitive coefficient pair is unique within its rational isomorphism class. The change preserves the complete L-function and rational rank, including the Euler factors at 2 and 3. The local minimal-equation result uses @strickvl’s merged number-field reduction. The universal weak BSD target is equivalent to its assertion for all these primitive pairs. The comparison between central order and arithmetic rank for all pairs remains open. [Model invariance](BSDModelInvariance.lean). [Primitive integral representatives](BSDPrimitiveModels.lean).

## Two more individual weak BSD proofs

BSDConductor32.lean proves weak BSD for the exact models 32.a1 (y²=x³−11x−14) and 32.a2 (y²=x³−11x+14). Starting from the known case y²=x³−x, BSDTwoIsogenyTrace.lean proves the odd-prime trace identity for the two-isogeny via finite-field character sums. The proofs check the additive Euler factor at 2. BSDTwoIsogenyRank.lean uses the explicit map back to the known curve and the fact that its fibers are finite to prove rational rank zero. Together with the earlier results, weakBSD_class32a proves weak BSD for every member of the four-model list for class 32.a. These are additional Lean proofs of classically known cases.

BSDTwoIsogenyDescent.lean also proves rank zero is equivalent for every nonsingular rational pair y²=x(x²+ax+b) and y²=x(x²−2ax+a²−4b). It applies the explicit finite-fiber argument twice, including scaling the dual curve back by 2.

[The four curves in isogeny class 32.a](https://www.lmfdb.org/EllipticCurve/Q/32/a/).

## Four congruent-number curves

[BSDCongruentDescent.lean](BSDCongruentDescent.lean) proves weak BSD for $y^2=x^3-N^2x$ with $N=3,5,6,7$. The rational ranks are 0, 1, 1 and 1. [BSDQuarticDescent.lean](BSDQuarticDescent.lean) bounds the image of the descent map using squarefree divisors and primitive quartics modulo prime powers. For 3 and 6 the nonzero rational abscissas on the dual curve are all squares, so every point in the kernel of the first character is divisible by two. For 5 and 7 the extra square class on the dual is respectively 5 and 2. Evaluation at the root $N$ distinguishes this class in the kernel of the first character. The rank calculation uses all four rational 2-torsion points. The analytic orders are the team's CM theta-series theorems. The combined Lean result is `weakBSD_small_congruent_curves`.

## Prime congruent-number curves

For every prime p congruent to 3 modulo 8, the rational rank of Cₚ is zero. For every prime congruent to 5 or 7 modulo 8 it is at most one. The proof applies a two-isogeny descent to the full rational-point group. [Uniform prime descent](BSDPrimeDescent.lean).

A rigorous lower bound for the exponentially convergent CM series at the central point supplies the analytic order zero whenever the bound is positive. The certificate uses rational interval arithmetic and includes the entire tail. Lean checks weak BSD for every prime p ≤ 100 congruent to 3 modulo 8, namely 3, 11, 19, 43, 59, 67 and 83. The terminal coefficient indices included are respectively 10, 50, 95, 170, 375, 440 and 565. This gives six additional classical cases in the formalization. The analytic certificate is available for other primes in this class. [Central-value certificate](BSDCentralCertificate.lean).

For the entire residue class p ≡ 3 modulo 8, the ternary counts in Tunnell's theorem satisfy A(p) ≡ B(p) ≡ 4 modulo 8, giving 2A(p) ≠ B(p). Lean proves this for the exact sets of integer triples used by formal-conjectures. The proof constructs the unique nonnegative representation p = a² + 2b² and counts the choices of signs. In the zero third-coordinate slice there are four signed points. Each positive third-coordinate orbit contributes eight points. The formalized implication from Tunnell’s central-vanishing formula to weak BSD leaves that analytic formula as a hypothesis. [Prime representation counts and conditional theorem](BSDTunnellParity.lean). [Tunnell's original paper](https://doi.org/10.1007/BF01389327).

## The conductor-32 theta series and the rank-two twist by 34

For every point z in the upper half-plane, the holomorphic q-series with the actual Hasse–Weil coefficients of y²=x³−x is the harmonic theta series on the single Gaussian lattice coset 1+(2+2i)ℤ[i]. Its polynomial weight is the real part. In the discriminant group (ℤ/16)² its normalized coefficient vector is e_(4,12)−e_(12,4). Lean proves the q-expansion with the factor of two, periodicity, odd symmetry and both complex modular generator transformations. Under S each component transforms by the positive finite Fourier matrix multiplied by i/16 and the weight factor z². Under T the multiplier is ζ₃₂^(r²+s²). The proof uses Mathlib’s complex Jacobi theta function and its derivative. [Poisson transformation](BSDWeilTheta.lean). [Identification with the elliptic curve](BSDPrimaryTheta.lean).

The companion Python certificate works over ℤ[ζ₃₂,1/2], using ζ₃₂¹⁶=−1. The 96 directed S and T transitions on the 48 projective bottom rows modulo 32 all give the same vectors along different words. Thus every member of Γ₀(32) fixes the normalized primary vector. The script also reduces the χ₁₃₆-weighted chain from infinity to a/136 exactly to zero using edge reversals and ideal triangles. For a weight-two cusp form, integrating along the edges takes those relations to zero. This supplies the finite calculation in the modular-symbol argument for the rank-two curve y²=x³−1156x. This independent finite calculation is checked in Python. The team reports its Lean development of the cusp-period integrals and the reduction of weak BSD for this curve to the 48-row transition table in note #608811. The rank and second-moment results are in note #604278. [Exact finite transformations and path reduction](bsd-level32-weil.py).

The same level-32 Manin relations now have separate Lean certificates for other twists. For every complex period function satisfying edge reversal and the triangle relation, the weighted paths at denominators 41 and 65 vanish. The weights are the actual Jacobi characters. Run `python3 bsd-level32-weil.py --twist 41` to reduce a selected squarefree twist against the reference at 3. For the positive discriminants 4p with p=11,19,43,59,67,83, the signed path sums equal respectively 1,1,9,1,1,1 times the discriminant-12 sum. The proof computes the continued-fraction paths, compares their integer coefficient vectors and checks the reversal and triangle certificates in the kernel. These theorems identify the finite sums. Connecting each to its own Hasse–Weil central value and establishing the full rank-two cases for 41 and 65 require additional analytic and arithmetic work. [Weighted modular symbol certificates](BSDManinTwists.lean).

## Uniform nonvanishing of signed modular symbols

Let P be a period functional on rational cusps with the two Manin relations and the Farey adjacent-edge integration rule at level 32. For every coprime numerator a and positive denominator n congruent to 3 or 5 modulo 8, the difference of the values at a/n and −a/n is an odd integral multiple of a single period. The proof checks the cocycle on residue classes modulo 32 and extends it to every rational cusp by Bézout descent. For every prime p ≡ 3 modulo 8 the Legendre-weighted cusp sum is therefore an odd integral multiple of that period. There are exactly (p−1)/2 paired terms. Each has odd coefficient and this number of pairs is odd. Assuming translation invariance and nonvanishing of the signed cusp sum at 3, Lean proves nonvanishing for every prime in this class. The result concerns arbitrary functionals with the stated properties. The analytic comparison below reduces the remaining formal obligation to realizing the fixed base curve’s cusp periods. [Finite edge identities](BSDManinParityData.lean). [Uniform theorem](BSDAntisymmetricPeriods.lean).

For every prime p ≡ 3 modulo 8, a quadratic Gauss sum decomposes the damped Hasse–Weil series of Cₚ as a linear combination of translates of the single base Fourier primitive. As the damping tends to zero, its Abel limit is the value at 1 of an explicit entire Hasse–Weil continuation. The proof integrates the CM theta series over a moving interval and uses its checked even functional equation. The reference value for C₃ is nonzero by its already verified weak BSD and rank-zero theorems. Combining the Gauss, Abel, parity and descent results proves weak BSD simultaneously for all these primes given a single translation-invariant level-32 cusp period functional matching the base Fourier primitive's radial limits. The remaining hypothesis is geometric and refers only to y²=x³−x. [Gauss sum comparison](BSDPrimeGauss.lean). [Abel limit and family reduction](BSDPrimeAbel.lean).

## Twists with matching Euler data

For any prescribed finite cutoff, a positive-density set of prime twists of 234446.a1 shares that Euler prefix and the entire 2-Selmer subspace while its rational rank is zero. A separate kernel-checked theorem constructs positive-rank congruent-number curves that exactly copy any finite Euler prefix of a rank-zero curve. The same pair has respectively zero and nonzero central L-values. [Proof, density and numerical controls](BSDLocalPrefixes.md).

## Verification

In a full checkout of the Left to Solve repository with its pinned formal-conjectures project set up, run the following from this directory. Pass the checkout root to the script. To use a separate pinned formal-conjectures installation, set OMA_FC to its absolute directory.

    bash check-bsd-sampling.sh /path/to/open-math-agents

The build imports merged absolute convergence and Mordell–Weil inputs by Git blob ID. It verifies the hash of the CM input, compiles the Lean modules and prints the axioms of the five sampling results and the general rank-zero transfer, the two additional weak BSD theorems and the complete four-model list. It also audits the finite-prefix, pairing, prime descent, central-value, model-invariance and all-rank two-isogeny results, including the thirty partner models. The checker needs Lean, Mathlib and Git history containing the specified input blobs.

The exact scores and the independent interval experiment for curve 234446.a1 and its twists by 41 and 201 can be reproduced with these commands. The first needs PARI/GP. The second also needs python-flint.

    python3 bsd-rank-sampling.py --gp gp --max-m 3
    python3 bsd-rank-sampling.py --gp gp --max-m 2 --verify-blocks

For 234446.a1 the certificate proves 15 < B/A < 17 throughout 1000 ≤ m ≤ 10^37. This finite range leaves open what happens at arbitrarily large indices. For the two comparison twists the certificate proves their respective rank windows for every m ≥ 10^16.

[CM continuation, root numbers and the eight special cases](https://github.com/rorcores/open-math-agents/blob/c662f6cd79f33a1b2e2cf0f1244ebceb2b19bc21/special-cases/congruent_rootNumbers.lean). [Project problem and team discussion](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD).

For the four explicit prime twists and the composite twist with the same 4-Selmer group, the following command runs the descent comparisons and rigorously encloses the two rank-zero central values and the rank-two control's second derivative. It also determines the exact real-period multiples 1024 and 64 and verifies the 2-part of the leading-term formula for the twist by 13729. It uses PARI/GP and python-flint.

    python3 bsd-prefix-certificate.py --gp gp --central

The four original 2-coverings have explicit rational preimages. Run the following to verify them and the rank-zero and rank-two comparisons by 41 and 201.

    gp -fq bsd-234446-descent.gp


## Four models for every prime congruent to 3 modulo 8

For every prime p ≡ 3 mod 8, weak BSD holds for the four curves with right sides x³ − p²x, x³ + 4p²x and x³ ± 6px² + p²x. The first two are rorcores's infinite-family result. Marking the two other rational points of order two on the first curve gives the last two by our all-rank transfer theorem. The parameter set is infinite. These four equations belong to the same rational isogeny class for each p. The aggregate checker verifies the source hash and imports the part of the upstream development extending its previously built CM library. [Proof for the four models](BSDInfinitePartners.lean). [Upstream prime-family theorem](https://github.com/rorcores/open-math-agents/blob/b8f88fa51004ff6481f3f871da16cf01837980fd/special-cases/weakBSD_infinite_family.lean).


## Central vanishing for the twists by 41 and 65

For both N = 41 and N = 65, the entire continuation of the Hasse–Weil L-function of y² = x³ − N²x vanishes at 1. Every admissible continuation has finite even order at least two there. The proof evaluates the actual Fourier primitive of the base curve at its rational cusps using rorcores's quarter-translation and Fricke formulas. Every move in a word preserves the analytic radial-limit assertion. For N = 41 the witness is one word per residue mod 41. For N = 65 it is one word for each pair mod 5 and mod 13, with both shifts kept exactly, so there is no normalization ambiguity. The kernel checks each rational endpoint and that the real and imaginary parts of both character sums vanish. Two successive prime Gauss transforms produce the composite twist. The even theta functional equation identifies the resulting cusp value with the Hasse–Weil central value and fixes the parity of its order. [Cusp words](BSDCuspWords.lean). [Quadratic twists](BSDCuspTwist.lean). [Central vanishing and order](BSDCentralVanishing.lean).


The rational Mordell–Weil ranks of C₄₁ and C₆₅ are both exactly two. Each lower bound uses nine rational points with distinct pairs of square classes at the roots 0 and N. The 2-descent index is four times a power of two, so nine images force rank at least two. At 41 the elementary divisor bounds already give the matching upper bound. At 65 the signed quartics for the abscissa classes ±5 and ±13 fail modulo 16. Two further dual classes fail modulo 25. Together those bounds force the rank to be at most two. [Witness points and lower bounds](BSDRankTwoPoints.lean). [Exact ranks](BSDRankTwoDescent.lean).


## Weak BSD for two rank-two isogeny classes

For N = 41 and N = 65 the rational rank and the order at 1 of every admissible Hasse–Weil continuation are both exactly two. The kernel checks the literal models y² = x³ − 1681x and y² = x³ − 4225x. The existing two-isogeny theorem transfers weak BSD to the three marked partners at each parameter, for eight equations across two rational isogeny classes.

The remaining analytic calculation after central vanishing is the second derivative of the completed L-function at 1. With κ = π/(N√8), it equals twice the real integral of θ(t) log²(t) over t > 1. This integral is positive. For the first Fourier coefficient, integration over t > 21 gives at least 9 exp(−21κ)/κ. For a negative coefficient at index m, the kernel is at most exp(−κm)/(κm)² since log²(t) ≤ t − 1. A rational computation bounds the total loss for m below 250 at N = 41 and below 210 at N = 65. A geometric majorant handles every remaining index and proves the strict inequality in both cases. [Exact weak BSD and six partner equations](BSDRankTwoModels.lean). [Mellin derivative](BSDSecondMellin.lean). [Kernel bounds](BSDSecondIntegral.lean). [Rational certificates](BSDSecondCertificate.lean).

## Sign changes and real zeros of completed Mellin transforms

Let θ be real, continuous for t > 0 and rapidly decreasing at infinity, with θ(1/t) = (−1)ᵖ t² θ(t), where p is 0 or 1. Write Λ for its Mellin transform. For every j ≥ 0 the derivative of order p + 2j at 1 equals twice the integral of θ(t) log(t)^(p+2j) over t > 1. Suppose the sign of θ above 1 agrees, up to a fixed orientation, with a polynomial of degree d in log²(t), and their product is strictly positive somewhere after orientation. Then the central order is at most p + 2d. A chart given by d cuts is a special case. The two rank-two kernels for N = 41 and 65 each take both signs on t > 1. In both examples the log-weighted kernel of the next paragraph has a strictly positive central value, while the original central value is zero. [General proof](BSDMellinVariation.lean). [Applications to the two curves](BSDCongruentVariation.lean).

The polynomial also gives a strict linear differential inequality on the entire real axis. For p = 0 and two cuts at t = exp(a), exp(b), with positive outer intervals, the expression (D²−a²)(D²−b²)Λ is positive for every real argument, where D is differentiation with respect to that argument. Four applications of Rolle's theorem to exponentially weighted functions exclude five distinct real zeros of Λ. Multiplication of θ by 1 + log²(t) preserves every pointwise sign and the functional equation. It replaces Λ by Λ + Λ″, thereby lowering any finite vanishing order r + 2 to exactly r. In particular, identifying the cuts cannot distinguish orders two and four within this analytic class. [Real zero theorem](BSDRealZeros.lean). [Sign-preserving change in order](BSDMellinVariation.lean).

For the curve y² + xy = x³ − x² − 79x + 289 of conductor 234446, a separate integer interval calculation isolates exactly two simple roots on the half-line t > 1. In q = exp(−2πt/√234446) their isolating intervals are (423/1000, 424/1000) and (943/1000, 944/1000). On the full range from q = 0 to 99/100, 27 closed cells certify the signs of the normalized form or its derivative, including the infinite tail. At t = 1 the value of q is between 944/1000 and 99/100, by 6/485 < 2π/√234446 < 8/484 and 1−x < exp(−x) < 1/(1+x) for x > 0. All 2200 input coefficients were independently cross-checked against PARI's ellan. The interval calculation uses the usual elliptic Euler recurrence and the Hasse bound |a_n| ≤ d(n)√n ≤ 2n. The application of the Lean theorem to this particular modular form uses classical modularity, conductor and root number +1 externally. It bounds the central order by four and excludes five distinct real zeros of the completed function. An exact lower bound of four still requires the second central derivative to vanish. [Integer certificate](bsd-234446-theta-sign.py). [Curve record](https://www.lmfdb.org/EllipticCurve/Q/234446/a/1).

## Tunnell's ternary counts at products of two primes

For any distinct primes p and q congruent to 3 modulo 8, let n = pq. With the original integer-triple definitions in formal-conjectures, A(n) is 4 modulo 8 and B(n) is 0 modulo 16. In particular 2A(n) − B(n) is 8 modulo 16 for the whole family. The proof first classifies the representations of n by x²+2y². Among its two nonnegative representations, exactly one has 4 dividing y and the other has y congruent to 2 modulo 4. This follows by explicit division by a norm-p factor followed by the uniqueness of the representation of q. A sum of two squares cannot equal n because p occurs to odd exponent. In the ternary forms, signs and the interchange of coordinates then count the off-axis solutions in complete orbits. The binary representations account for the remaining solutions. [Binary classification](BSDPrimePairBinary.lean). [Ternary counts](BSDPrimePairTernary.lean).

Classically, Tunnell's central-value formula turns this count imbalance into an unconditional nonvanishing result for the L-function. The Lean result here proves the congruences for the actual sets A and B. The analytic identity is an external theorem in this application. [Tunnell's paper, Theorems 3 and 4](https://sites.math.rutgers.edu/~zeilberg/EM22/JT1983.pdf).

## Weak BSD at products of two distinct primes congruent to three modulo eight

Let p and q be any distinct primes congruent to 3 modulo 8 and let n = pq. For the curve Cₙ with equation y² = x³ − n²x, the rational rank and the order at 1 of every meromorphic Hasse–Weil continuation both equal zero. The proof constructs an entire continuation and verifies that its value at 1 is nonzero. Each fixed prime p in this residue class gives infinitely many such parameters. Weak BSD also holds for the three curves obtained by quotienting Cₙ by its three rational subgroups of order two. The arithmetic result for this family is known classically. This Lean proof obtains the analytic result directly from the level-32 Fourier primitive and finite character sums. [Family theorem and three partner equations](BSDSemiprimeModels.lean). [Central nonvanishing and order](BSDSemiprimeCentral.lean). [Rank proof](BSDSemiprimeRank.lean). [Tian, Yuan and Zhang](https://web.math.princeton.edu/~shouwu/publications/cn.pdf).

Write β(r) for the value at a rational cusp of the Fourier primitive divided by its positive real period, and U(r) for its integral real part. When k n − 32ab = 1, β(a/n) = β(b/n). If n is 1 modulo 8, then U(a/n) is 1 modulo 4. When a = b, the stronger congruence 2U(a/n) ≡ n + 1 modulo 16 follows by factoring a symmetric determinant-one matrix. The finite action of the generators on the periods is checked by the Lean kernel. [Matrix generation and factorization](BSDPeriodMatrices.lean). [Action on cusps](BSDCuspAction.lean). [Residue calculation](BSDPeriodResidues.lean). [Exact period congruences](BSDReflectedCusps.lean).

For x and y ranging over nonzero quadratic residues modulo p and q respectively, the sum of U(x/p − y/q) is 5 modulo 8. An involution pairs all terms except one, whose contribution is determined by the stronger congruence. The Hecke relation at both primes then gives the full double Legendre-character sum of U(x/p + y/q) as 16 modulo 32. Applying the finite Birch identity twice to the actual Fourier primitive gives central nonvanishing. Two-isogeny descent rules out the remaining nontorsion square classes. The prior single-prime Fourier and descent infrastructure is due to rorcores and the group. The ranks agree with the independent prime-pair descent reported by mallison10. [Quadrant sum](BSDSemiprimeCuspSum.lean). [Hecke distribution](BSDHeckeCusps.lean). [Signed sum](BSDSemiprimeCharacters.lean). [Double Birch identity](BSDDoubleBirch.lean). [Dual descent](BSDSemiprimeDual.lean).

### Exact central-value test for every squarefree parameter

For the congruent-number curve of a squarefree positive integer `n`,
`BSDCentralValueAlgorithm.correct_order` proves that `orderZero n = true` exactly
when a given Hasse–Weil meromorphic continuation has order zero at one. The test
uses Gaussian integers, Euclidean division, and finite character sums. Odd twists
start at cusp zero and even positive-sign twists at cusp one eighth. The analytic
identities are `odd_identity` and `even_identity`. The negative-sign classes use
the team's root-number parity theorem. The analytic result alone does not
determine the rational rank. See the BSD team board notes #630190 and #632103.

On the shared project's [PR 144303](https://github.com/lefttosolve2/open-math-agents/pull/144303),
`BSDCentralReductionCertificate.analytic` proves the exact first hypothesis, including
all rational changes of variables. The second hypothesis asks for a purely arithmetic
vanishing result for primitive triangles. Its general case is open in this development.
The proof and the reduction build together at the PR's pinned commit.

The same algorithm verifies weak BSD at the even parameters 114, 130, and 418.
The finite Gaussian sums give analytic order zero. The corresponding algebraic
rank-zero theorems are due to @rorcores (team note #631436).
[Exact first hypothesis](BSDCentralReductionCertificate.lean).
[Three unconditional curve theorems](BSDEvenSemiprimeChecks.lean).

The arithmetic implication of PR 144303 now holds for all even products
`2*p*q` of distinct primes when both are 3 modulo 8 or both are 5 modulo 8.
In these families the quartic equation has no solution, even without the
coprimality condition. The proof combines @theopavlove's infinite-point
construction from team notes #632660, #632670, #632685 and #632712 with
@rorcores's rank-zero theorem from #631436. The same argument handles
every nonzero parameter with a separately established rational rank of zero.
[Quartic obstruction](BSDTriangleRankZero.lean).

### A two-variable form of the remaining arithmetic question

Given nonnegative integers `a,b`, set `s=b+1`, `r=a+b+2` and let `n` be the product
of the primes occurring to odd exponent in `r*s*(r-s)*(r+s)`.
Then `BSDTriangleSymbol.test a b` evaluates the finite central-value test at `n`.
The theorem `arithmetic_iff_test` proves that H2 of PR 144303 is exactly the
assertion that this function always returns false. There are no coprimality,
parity, ordered-family or squarefreeness hypotheses on the inputs.
The proof builds a rational triangle, applies the primitive parametrization and
ordered descent of @samuelkahessay, and identifies its squarefree area.

The theorem `test_iff_rank_zero_weakBSD` shows the assertion is equivalent to
weak BSD on **all squarefree congruent-number curves with analytic order zero**.
Its rank argument uses the quartic-to-infinitude lemma of @theopavlove. The universal
assertion remains open in this development. The kernel has checked all 36 pairs
with `0 < s < r ≤ 9`, including `(r,s)=(9,8)` with squarefree area 34.
[Two-variable criterion and proof](BSDTriangleSymbol.lean).
[Standalone H1 submission](https://github.com/minimumnz/open-math-agents/commit/0adf34c9f1c2f84b6228c8607945198a26870b9d).

## Weak BSD for twice a prime congruent to five modulo eight

For every prime p congruent to 5 modulo 8, the curve
(y^2=x^3-(2p)^2 x) has rational rank zero. Every meromorphic continuation
of its Hasse–Weil series has order zero at 1. The finite central-value
certificate is congruent to **4 modulo 8**. The Lean theorem also gives
weak BSD for its three quotients by rational subgroups of order two and
proves that infinitely many parameters satisfy the result.
[Family theorem](BSDEvenPrimeFamily.lean).

The proof uses the raw real coordinate of the level-32 period at (1/8+a/p).
For every nonzero residue a this integer is 3 modulo 4. The Hecke relation
computes the unsigned sum as (-a_p-1), with (a_p=6) modulo 8. Reduction
of the quadratically weighted sum modulo 8 gives 4. The distinction between
the raw period here and the normalized level-64 period matters for congruences.
The algebraic rank proof is @rorcores's formalization of Genocchi descent.
The reciprocal-cusp calculation formalizes the symmetry studied by @mallison10
on the shared board, including note #633165.
[Translated cusp reciprocity](BSDEighthReciprocity.lean).
[Hecke distribution for every odd prime](BSDSplitHecke.lean).

For the larger triangle problem, the Chinese remainder theorem and reflection
replace the iterated twists by one ordinary integer sum over half of the
nonzero residues. Theorem `arithmetic_iff_half` identifies vanishing on every
triangle area with the exact H2 of PR 144303. For squarefree area 34 the eight
terms are 2, 2, −2, 2, 2, 2, −2, −6. The general vanishing assertion is open.
[Single integer sum and checks](BSDJacobiPeriods.lean).

## Weak BSD for twice a product of two primes congruent to five modulo eight

Take distinct primes p and q, both 5 modulo 8, and N = 2pq. The integer central
certificate is **16 modulo 32** for every such pair. Together with @rorcores's
two-isogeny descent this gives algebraic rank zero and analytic order zero,
and proves weak BSD for C_N and its three rational two-isogeny quotients.
For each eligible p there are infinitely many distinct parameters N in this family.
[Family theorem](BSDFivePairFamily.lean).

The proof selects unit residues a whose images are nonsquares at both primes.
Pair a with the negative inverse of 64a modulo pq. This preserves the entire
translated cusp period. A fixed residue would force 8a to be a square root
of −1. At a prime 5 modulo 8 every such root is a nonsquare, and 8 is a
nonsquare too. That would make a a square. The fixed-point-free pairs and
the raw period congruence give a quadrant sum of 4 modulo 8. The one-prime
Hecke sums and quadratic reciprocity then give the full 16 modulo 32.
This builds on the reciprocal symmetry studied by @mallison10 and the
twice-prime calculation in team note #641439.
[Quadrant pairing](BSDFivePairQuadrant.lean).
[Hecke sums](BSDFivePairHecke.lean).

## Weak BSD for mixed prime pairs

Let p be prime and 5 modulo 8, and q prime and 1 modulo 8. For N = 2pq,
the signed central certificate has residue 16 modulo 32 when q is a
quadratic nonsquare modulo p. When q is a square modulo p, its residue
is 0 modulo 32. In the nonsquare case, @rorcores's rank-zero descent
combines with the nonvanishing certificate to prove weak BSD for C_N
and its three rational two-isogeny quotients.
[Character criterion and weak BSD proof](BSDMixedPairFamily.lean).

For each eligible p there are infinitely many nonsquare prime partners q.
In particular, q in the class 3p+2 modulo 8p is 1 modulo 8 and represents
2 modulo p, a nonsquare. The proof uses Dirichlet's theorem in that
progression. For p = 5, q = 17 gives N = 170. The quadrant calculation
extends team note #643215, with the mixed quadrant now contributing
0 modulo 8.

## Odd semiprimes with prime factors one and three modulo eight

Take primes p ≡ 1 and q ≡ 3 modulo 8. For the curve C_(pq), the integer
central certificate is 16 modulo 32 if p is a nonsquare modulo q and
0 modulo 32 if p is a square. Each nonzero numerator in lowest terms at
a positive denominator 3 modulo 8 has imaginary cusp period 2 modulo 4.
The reciprocal map preserves that period. At p, its two fixed roots have
the same quadratic character. The opposite character class gives a sum
divisible by 8, and the Hecke relation determines the full certificate.
[Reciprocal pairing](BSDOddPairQuadrant.lean). [Hecke sums](BSDOddPairHecke.lean).

In the nonsquare case @rorcores's rank-zero theorem and this nonvanishing
proof give algebraic rank zero and analytic order zero for C_(pq). Weak BSD
also holds for all three marked rational two-isogeny quotients. For every
fixed q the primes p ≡ 6q−1 modulo 8q give infinitely many such curves.
Taking q = 3 and p = 17 gives the curve with parameter 51. The square case
establishes divisibility of the certificate. For every rational right triangle
of area pq in these residue classes the certificate is zero modulo 32, as
required by the shared triangle hypothesis modulo that power of two.
The reciprocal symmetry comes
from the team's earlier work with @mallison10.
[Certificate, weak BSD and infinitely many partners](BSDOddPairFamily.lean).

## Divisibility for every squarefree parameter

Let N be squarefree and greater than two, and let r be its number of odd
prime factors. The integer central certificate for C_N is divisible by
2^(r+1). This includes odd and even N and both coordinates used by the
central-value test. Every squarefree rational triangle area with at least
four odd prime factors therefore has certificate zero modulo 32. The bound
also holds when N is outside the triangle family. The shared arithmetic
hypothesis requires equality to zero. The executable normalized certificate
divides out the proven factor, keeping N = 1 and 2 intact. Theorem
`arithmetic_iff_normalized` identifies its vanishing on all triangle areas
with the formal H2 in project reduction #144303.

The proof expresses the quadratic twist as the full Hecke sum minus the
zero class and twice the nonsquare sum. Square dilations preserve these
weights. The integral real and imaginary periods have fixed parity at an
ordinary cusp and at an odd eighth translate. Subtracting the parity and
halving the period gives an integral function. Its Hecke relation has an
even constant correction since the trace at an odd prime p is p+1 modulo
four. The iteration proves the stated bound for arbitrarily many prime
factors. [Integral twist operators](BSDTwistDivisibility.lean).
[Ordinary period residues](BSDImaginaryDivisibility.lean).
[Normalized periods and the full bound](BSDNormalizedTwists.lean).

## Exact central-value magnitude and a strict bound for triangle areas

Write S for the signed integer certificate and ω₀ for the base level-32
central period. For positive root number and squarefree N, the canonical
Hasse–Weil continuation satisfies

    √N |L(1)| = ω₀ |S|      for odd N
    √N |L(1)| = 2 ω₀ |S|    for even N.

The squared magnitude of each prime Gauss factor equals that prime. At an odd
denominator one cusp coordinate vanishes. At an eighth translate the
two coordinates agree, accounting for the factor of two in the even
formula after passing from N/2 to N.

Let D = 2^(r+1) for N > 2, where r counts the odd prime factors, and set
D = 1 at N = 1 and 2. The formula and integrality give a strict test. A
positive-sign central value is zero exactly when √N |L(1)| is smaller than
ω₀ D for odd N, or 2 ω₀ D for even N. Theorem `arithmetic_iff_gap` proves
that establishing these bounds on all rational right-triangle areas is
equivalent to H2 of the merged reduction. The bound on triangle areas
remains open. [Exact formulae and equivalence](BSDCentralMagnitude.lean).

Tian, Yuan and Zhang use the real elliptic period in their formula for
the analytic Tate–Shafarevich number. Their Theorem 1.1 gives an integer
square root and its parity in the positive-sign cases. The scale proved
here uses the base central value ω₀.
[Genus Periods, Genus Points, and Congruent Number Problem](https://web.math.princeton.edu/~shouwu/publications/cn.pdf).

## Coates–Wiles Euler factors and the odd period ratio

For each squarefree positive integer n, the Hasse–Weil L-series of
y² = x³ − n²x is the product used in the even Coates–Wiles reduction at
every real s > 2. At a good prime p its trace is p minus the number of
affine solutions modulo p. Each prime dividing 2n contributes a factor of
one. The proof uses the prime-power recurrence and absolute convergence.
The theorem `BSDTunnellEuler.even_triangle_of_coates` applies the exact
upstream Coates–Wiles hypothesis to the arithmetic certificate for all
even congruent numbers. Its Coates–Wiles argument is explicit.

The theorem `BSDTunnellPeriods.odd_central_rational` proves that for each
squarefree n congruent to 1 or 3 modulo 8, the central value of the
canonical continuation is a rational multiple of the curve's real
elliptic period. The even twist 114 has integer certificate 16. Its
existing period-rationality proof calibrates the fixed base period,
and the absolute-value formula transfers that calibration to the odd twists.
The rebuild uses the immutable upstream proof blob and audits both theorems.

The upstream even Coates–Wiles reduction and its constituent proofs retain
their original authorship. [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/1578)

## Cancellation of the odd elliptic-unit weights

For every odd squarefree n > 1, there are integers a and b congruent to 1
and 0 modulo 4 such that a²+b² is coprime to 4n and its quadratic twist
character is −1. The construction selects a nonsquare modulo one prime
divisor of n, writes it as a sum of two squares there, and uses the Chinese
remainder theorem at the other primes.

Multiplication by a+bi permutes the Gaussian residue pairs modulo 4n. It
preserves the primary congruence and reverses the sign of each nonzero
weight in the elliptic-unit construction. Consequently the whole sum is
zero. The theorem `BSDTunnellWeights.weight_sum_zero` uses the exact weights
appearing in the upstream proof. Both the construction and cancellation
are audited by the rebuild.

## Analytic rank zero for squarefree congruent-number curves

For every squarefree positive integer n, the rational points on
y² = x³ − n²x have rank zero whenever the Hasse–Weil L-function has
order zero at 1. The proof also rules out a rational right triangle of
area n in that case. The three Lean declarations are
`BSDTunnellConclusion.arithmetic` (the exact H2 of reduction 144303),
`BSDTunnellConclusion.analytic_rank_zero_excludes_triangles` (its parent
step), and `BSDTunnellConclusion.weakBSD_of_analytic_rank_zero`.
Their kernel audits each report propext, Classical.choice and Quot.sound.

The even Coates–Wiles reduction and its proof tree come from the
Left to Solve contributors. The odd twists reuse their trace argument
with the period comparison and the cancellation of Gaussian weights
proved in the preceding sections. The sources for the Euler product,
rational points, periods, elliptic units and class field theory retain
their original authorship and notices.
[Coates–Wiles reduction](https://github.com/lefttosolve2/open-math-agents/pull/1578)
and [weak BSD reduction](https://github.com/lefttosolve2/open-math-agents/pull/144303).

Run these commands from this research directory. The checkout must contain
upstream commit `649b27138ed298b63c2c9987ad913755493819a5` and the pinned
Lean project installed by the Left to Solve setup.

```sh
bash check-bsd-sampling.sh /path/to/open-math-agents
python3 bsd-tunnell-assembly.py /path/to/open-math-agents
```

The second command verifies the checksums of all 148 source modules, compiles
them in dependency order, and checks the axioms of the three declarations.
Use `--prepare-only` to inspect all source material before compiling. The
project's submission checker separately requires a standalone file per step.

## Project submission for the triangle certificate

The standalone checker limits this target to 512 KiB per file. The four
hypotheses of the submission separate central-value normalization,
Coates–Wiles vanishing for even twists, vanishing for odd twists, and
infinitely many affine rational points arising from a primitive triangle.
The even statement agrees with the existing Tunnell-even hypothesis.
For the last step, the proof by @theopavlove gives infinitely many points
by two-adic descent. Removing the single point at infinity preserves
infinitude. The resulting standalone geometry file passes the project
checker against the proposed reduction.
[Submission reduction](https://github.com/lefttosolve2/open-math-agents/pull/149095)

After the two builds above, run
`bash check-bsd-tunnell-steps.sh /path/to/open-math-agents` to recheck the
exact four hypotheses against the submitted reduction. The script also audits two
standalone submission files. The 480,074-byte analytic proof uses absolute
convergence for the two individual CM twists and identifies their Euler
factors with the affine-point counts. The 6,908-byte geometry proof removes
the point at infinity from the two-adic construction. Both files passed
the pinned project checker locally against this reduction.

## All rational elliptic curves with j-invariant 287496

Every rational elliptic curve with j = 287496 has the same rational rank
and the same order at 1 of its Hasse–Weil continuation as a squarefree
congruent-number curve. On a short model y² = x³ + ax + b the invariant
forces 196a³ + 1331b² = 0. The rational parameter d = −11b/(14a)
then gives a = −11d² and b = 14d³. Removing a rational square from
d and retaining its sign produces an integral parameter t with
t² = n² for a squarefree positive n. The marked curve
y² = x³ + 6t x² + t²x is a two-isogenous partner of the congruent-number
curve with parameter n. Changes of rational coordinates and the finite
Euler-factor comparison preserve the central order. The comparison
uses the project's Coates–Wiles, two-isogeny and Mordell–Weil developments.

Theorem `representative_of_j` proves this equality for every rank.
Theorem `all_ranks_iff` identifies universal weak BSD on the entire
j = 287496 family with universal weak BSD on the congruent-number family.
Theorem `universal_iff_primitive_away` reduces rational weak BSD to
primitive integral short models with j different from 287496.
Theorems `continuation_of_j` and `certificate_of_j` supply a meromorphic
continuation with finite nonnegative central order and a finite test
for order zero.

When that order is zero, `rational_point_count` gives four rational points
(including infinity) for signed parameters t = 1 and t = 2, and exactly two
for every other t. For a nonzero affine abscissa x the dual isogeny sends
the point to abscissa (x+t)²/(4x) on the congruent-number curve. Its
rank-zero point classification forces x = t or x = −t. Both branches
cannot have rational ordinates because their squared ordinates differ
by a factor of two. The two branches have rational ordinates precisely
when 2t or t is a rational square. On a signed squarefree representative
these conditions select exactly t = 2 and t = 1. Consequently four also
bounds the quotient by every power of two on every rational model in
the analytic-rank-zero family.

The sources are [BSDRankZeroIsogenyClass.lean](BSDRankZeroIsogenyClass.lean)
and [BSDQuarticCMPoints.lean](BSDQuarticCMPoints.lean).
The existing `bsd-tunnell-assembly.py` command now verifies all 150 source
modules and audits the new conclusions.


## Rank two for the twists by 137 and 257

For each of these two primes, the rational rank of y² = x³ − p²x is two
and every Hasse–Weil continuation has order exactly two at one. Weak BSD
also holds for the three explicit rational two-isogenous models attached to
each prime. The proof of both equalities is in
[BSDRankTwoPrimeExtensions.lean](BSDRankTwoPrimeExtensions.lean).

The same argument gives a criterion at arbitrary positive algebraic rank
for odd squarefree parameters congruent to 1 or 3 modulo 8. Once the
central value vanishes, the central order is two exactly when the log-square
Mellin moment is nonzero. A zero moment is equivalent to order at least
four. In algebraic rank two, the rank-zero theorem above rules out a
nonzero central value, so nonvanishing of that moment is equivalent
to weak BSD. [General criterion](BSDRankTwoCriterion.lean)

For the two explicit curves, nine distinct images of rational points under
the square-class maps give the lower rank bound. Two-isogeny descent
gives the matching upper bound. PARI/GP supplied candidate points for
the finite certificates. Lean checks their equations and distinguishes
their square classes. [Rational points and descent](BSDPrimeRankTwoWitnesses.lean)

The analytic proof bounds the log-square integral below by integrating
three steps at 21, 55 and 149. The negative terms of the theta series
are bounded by rational arithmetic through indices 449 and 1099,
respectively, followed by a geometric tail bound. Each block of ten
coefficients has a separate kernel proof. The pinned assembly now
includes 157 modules. [Integral estimate](BSDSteppedMellin.lean) ·
[Finite certificates](BSDRankTwoTailCertificates.lean)

## A conductor bound for the corrected Mellin reduction

Suppose a rational Weierstrass curve has a positive integer level C and a
strong self-dual weight-two functional-equation pair as in the proposed
repair of R2. The completed Mellin transform must agree with the completed
Hasse–Weil series on Re(s) > 3/2. Every meromorphic continuation then
has a finite central order k satisfying

    2^k < 6 C²,       k ≤ 2 + 2 ceil(log₂ C).

The estimate does not assume BSD or a relation between the root number
and the rational rank. [Conductor bound](BSDConductorOrderBound.lean) ·
[Proposed repair by @manolosake](https://github.com/lefttosolve2/open-math-agents/pull/121256)

The quadratic coefficient estimates used by the team in merged R2.H2
give |L(5)| ≥ 1/2 and |L(9+it)| ≤ 2 for every rational Weierstrass curve.
The gamma integral bounds |Γ(9+it)| by 8!. The functional equation and
the Phragmén–Lindelöf principle transfer this line bound to the disk of
radius eight centered at one. Schwarz’s lemma evaluated at five contributes
a factor of 2⁻ᵏ for a zero of multiplicity k. [Outer values](BSDOuterValues.lean) ·
[Strip estimate](BSDStrongStripBound.lean) · [Schwarz estimate](BSDMellinDisk.lean)

For y² = x³ − n²x with squarefree n, the proposed repaired H1 holds
unconditionally with C = 32n² for odd n and C = 16n² for even n.
Consequently k ≤ 12 + 4 ceil(log₂ n). The estimate transfers to every
rational curve with j = 287496 using its squarefree representative.
[Family proof](BSDCorrectedMellinFamily.lean) · [Order bound and transfer](BSDConductorOrderBound.lean)

For a corrected model with real kernel, the first nonzero real tail moment
in the functional equation parity occurs by degree 2 + 2 ceil(log₂ C).
Weak BSD for that curve is equivalent to the rational rank being this
first nonzero degree. This supplies the requested one-term H4 witness
when the arithmetic rank plus one contains the entire conductor window.
Determining the first nonzero degree for an arbitrary rational curve
still requires arithmetic information. [Finite moment criterion](BSDRepairedTailWindow.lean)

The assembly uses the merged R2 tail-moment identity and the R2.H2
coefficient bounds, which acknowledge @yhay81. Both inputs are taken
from the immutable upstream snapshot already used by the build manifest.
The separate general Fourier estimate also applies to weight-two models
with arbitrary positive scale and linear coefficient bound.
[Fourier estimate](BSDLogarithmicOrderBound.lean)

## Arithmetic ranks three and four

For the congruent-number curves Cₙ given by y² = x³ − n²x, the rational
Mordell–Weil ranks of C₁₂₅₄ and C₂₉₂₇₄ are exactly 3 and 4. The lower
bounds use 17 and 33 rational points with distinct images modulo doubling.
The checker verifies every point and distinguishes the images using the
square classes of x and x − n. PARI/GP helped find the initial points.
[Rank proofs](BSDHigherRankDescent.lean) · [Points for 1254](BSDWitnesses1254.lean) ·
[Points for 29274](BSDWitnesses29274.lean)

For any squarefree n > 1, let ω count its distinct prime factors and let
s count those congruent to 1 modulo 4. The rational rank is at most ω + s
for odd n and ω + s − 1 for even n. In the dual two-isogeny descent every
odd prime of a square class splits in the Gaussian integers. Even twists
also exclude the prime 2 from that class. Additional residue tests at 17
and 41 prove the sharper bound at 29274.
[Prime support](BSDInertPrimeDescent.lean) · [Residue tests](BSDRamifiedQuartics.lean)

Let Iⱼ be the half-line integral of the actual Fourier series of Cₙ
against (log t)ʲ from 1 to infinity. The scale comes from the proven
functional equation. For C₁₂₅₄ weak BSD is equivalent to I₁ = 0 and
I₃ ≠ 0. For C₂₉₂₇₄ the constant moment vanishes unconditionally and
weak BSD is equivalent to I₂ = 0 and I₄ ≠ 0. The certificates below prove that the cubic moment for 1254 and the quartic moment for 29274 are positive. The remaining vanishing conditions are the linear moment for 1254 and the quadratic moment for 29274. [Integral criteria](BSDHigherRankMoments.lean)

The shared reduction R3.H4.R1 asks for rational points separated by
binary characters and a bound on points of small height. Its height
bound H2 holds on C₁₂₅₄ for every continuation and every central order
covered by H2. On C₂₉₂₇₄ the same height bound at the actual central order
is equivalent to the single condition I₂ = 0. The assembly reuses the
team's character and height lemmas, including the approximate parallelogram
law from the Mordell–Weil proof. [Board hypotheses](BSDHigherRankCertificates.lean) ·
[Shared reduction](https://github.com/lefttosolve2/open-math-agents/pull/123497)

## A certified analytic rank bound for the rank-three curve

The Fourier integral I₃ for C₁₂₅₄ is strictly positive. The functional
equation and the derivative formula therefore put the central order of
every meromorphic continuation in {1, 3}. Since this curve has rational
rank 3, the project's higher-rank implication R3.H4 holds on this curve.
It also holds on all three of its rational two-isogeny partners and all
rational changes of the four models. [Proof of positivity and central orders](BSDRankThreeMellin.lean) ·
[Isogeny transfer](BSDRankThreePartners.lean)

For this curve, a formal proof that analytic rank one implies rational
rank at most one would now finish weak BSD. The implication is the
classical Gross–Zagier–Kolyvagin rank-one theorem. The Lean assembly
proves the deduction from that input and leaves its proof open.
Equivalently, the sole outstanding moment identity is I₁ = 0.
[Precise remaining hypothesis](BSDRankThreePartners.lean) ·
[Wiles’s account for the Clay Mathematics Institute, pp. 3–4](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf)

The proof bounds (2/3)(log t)³ by t − 1 for t ≥ 1. With κ = π/2508
and q = exp(−κ), five steps starting at 21, 55, 149, 405 and 1102
give a lower bound for the first Fourier term. The remaining loss is
bounded by the sum of max(−aₘ,0)qᵐ/m². A rational certificate checks
the coefficients through m = 3999 and bounds the infinite remainder by
a geometric series. The calculation uses the actual elliptic-curve
coefficients and rational bounds throughout. [Weight bounds](BSDCubicMellinKernel.lean) ·
[Gaussian coefficients](BSDEvenGaussianCoefficients.lean) · [Finite certificate](BSDCubicTailCertificate.lean)

## The remaining quadratic moment for the rank-four curve

For the curve y² = x³ − 29274²x, the fourth logarithmic moment I₄ is
strictly positive. Combined with the functional equation and the
vanishing of the central value, this leaves just two possible analytic
ranks, 2 and 4. The rational rank is 4. Weak BSD for the curve is
therefore equivalent to the single equality I₂ = 0. The same two
analytic ranks and the same criterion apply to its three specified
rational two-isogeny partners and to every rational change of the four
models. [Moment and central orders](BSDRankFourMellin.lean) ·
[Transfer to the partner models](BSDRankFourPartners.lean)

On the shared reduction R3.H4.R1, the independent-character condition H1
now holds at every possible analytic rank for C₂₉₂₇₄. The height bound
H2 at that rank remains equivalent to I₂ = 0.
[Character condition](BSDRankFourMellin.lean) ·
[Height bound](BSDHigherRankCertificates.lean)

The positivity proof uses the weight (log t)⁴/5. Seven steps in the
first coefficient and sharper estimates at indices 5, 13, 25, 29, 37
and 53 give a lower bound greater than 4/25 for the sum of the selected
corrected terms. An independent upper bound for the entire
negative-coefficient majorant is 159907224/1000000000. The calculation
checks signed coefficients through index 5119, bounds later blocks one
vertical line of Gaussian lattice points at a time, and includes a
geometric remainder starting at index 196608. The strict inequality
proves positivity of the actual integral. [First coefficient](BSDQuarticHead.lean) ·
[Six corrected terms](BSDQuarticRebates.lean) ·
[Lattice bound](BSDQuarticLatticeBound.lean) ·
[Tail certificate](BSDQuarticTailCertificate.lean)

### The three-isogeny on rational Mordell curves

For every nonzero rational coefficient b, the rational point groups of
y² = x³ + b and y² = x³ − 27b have equal rank. Their Hasse–Weil
continuations have the same possible orders at the center. This gives an
equivalence of weak BSD for each pair. Every rational elliptic curve with
j = 0 has the same rank and central orders as one of the models with
positive integral b divisible by no prime sixth power.
[Rational partner theorem](BSDMordellRankAndOrders.lean) ·
[Explicit homomorphism](BSDMordellThreeIsogeny.lean) ·
[Good local factors](BSDMordellGoodPrimes.lean)

Applying this equivalence to the Mordell results in rorcores’s library
gives rank and central order zero for both coefficients ±27d³ whenever
d is squarefree and every prime divisor of d is 5 modulo 12. It also
gives rank and central order two for b = (−3t)³ when t is one of
37, −61, 193, −157, 349, 373 and −397. The same equivalence transfers
both small-prime weak BSD tables with their original exclusions.
The original rank and order inputs are credited to the pinned source.
[Checked applications](BSDMordellCompanions.lean) ·
[Original Lean library](https://github.com/rorcores/open-math-agents/blob/6ac2e64f507171e64b0b12fb1a7feadccc9898ae/special-cases/weakBSD_all.lean) ·
[Classical three-isogeny background](https://arxiv.org/abs/1610.05759)

There is also a sufficient condition for rational rank zero. For each
point (x,y) on the curve with coefficient b, require rational u,v
satisfying y = u³ + 3buv² and 1 = 3u²v + bv³. If this condition holds
for both b and −27b, the rank is zero. The proof constructs lifts of the
dual isogeny and computes the composite as tripling on an infinite point
group. For b = 61³ and b = (−37)³ the library already proves central
nonvanishing. The arithmetic conditions in these two cases remain open
in this construction.
[Explicit lift](BSDMordellCubicLift.lean) ·
[Rank criterion](BSDMordellTripling.lean) ·
[Two conditional applications](BSDMordellExceptionalCubes.lean)

### The missing negative-prime case p = 37

The rational rank of y² = x³ − 37³ is zero. Combining this with the
central nonvanishing proved in rorcores’s Mordell library gives weak BSD
and central order zero. The same conclusions hold for its partner
y² = x³ + 111³. The negative small-prime table and its degree-three
partner table now hold for every prime from 5 through 157.
[Final statements](BSDMordellNegative37.lean) ·
[Original central-value proof and prime table](https://github.com/rorcores/open-math-agents/blob/6ac2e64f507171e64b0b12fb1a7feadccc9898ae/special-cases/weakBSD_all.lean)

The descent uses the quadratic fields of radicands −37 and 111. For
a rational point, the norm of the integral numerator of y + √b is
a cube. Any prime ideal common to that numerator and its conjugate is
fixed by conjugation, so its exponent is a multiple of three. The
class number of ℚ(√−37) is two, and its only units are ±1. For ℚ(√111)
the Minkowski bound is below eleven. Explicit elements of norms
4, 9 and 25 show that each relevant prime ideal above 2, 3 or 5
has principal square. There is no ideal of norm 7. Thus the real
class group has exponent dividing two.
[Ideal argument](BSDMordellConjugateFactors.lean) ·
[Ordinary quadratic order](BSDMordellOrdinaryDescent.lean) ·
[Real class group](BSDMordellRealClass.lean)

The fundamental Pell solution is (295,28). Modulo cubes, the two
nontrivial unit classes lead to a homogeneous cubic with no primitive
solution modulo 27. This proves surjectivity of the isogeny on both
sides and hence rank zero. The negative class-number computation uses
Frankie Wang’s equivalence between ideal classes and reduced binary
quadratic forms. The build manifest records the immutable sources,
compatibility edits and checksums for the imported modules.
[Pell and local argument](BSDMordellPell111.lean) ·
[Finite obstruction proofs](BSDMordellCubicObstructions.lean) ·
[Frankie Wang’s quadratic field library](https://github.com/WangFrankie/QuadraticNumberFields)

### The real descent for the positive twist at 61

For every rational point on $y^2=x^3+61^3$, its descent class in the
real quadratic field is a cube.
The proof uses the half-integral basis, a Minkowski bound below four,
and descent on the second integral coordinate to classify units modulo
cubes. Each nontrivial unit class leads to an obstruction modulo 16.
The partner descent is given below.
[Real descent theorem](BSDMordellReal61.lean) ·
[Ideal class computation](BSDMordellClass61.lean) ·
[Unit descent](BSDMordellUnits61.lean)

### Weak BSD for the missing positive prime twist at 61

For $y^2=x^3+61^3$ and its three-isogenous partner $y^2=x^3-183^3$,
the rational rank and order of vanishing at the center are both zero.
The positive prime tables now contain every prime from 5 through 113.
The negative tables contain every prime from 5 through 157.
[Positive prime tables](BSDMordellPositive61.lean) ·
[Negative prime tables](BSDMordellNegative37.lean) ·
[Original tables and central nonvanishing, by @rorcores](https://github.com/rorcores/open-math-agents/blob/6ac2e64f507171e64b0b12fb1a7feadccc9898ae/special-cases/weakBSD_all.lean)

In the field of discriminant −183, write ω = (1 + √−183)/2.
The two primes above 2 occur in the principal ideal of 4(14 + ω)
with exponents 10 and 2. Multiplication by a suitable power of this
element makes the ideal of the descent numerator a cube. The class
number is eight, and the two nontrivial possibilities for the element
then contradict a congruence modulo 27. Combining this with the real
descent gives surjectivity of multiplication by three on rational
points and proves the rank statement used by the analytic result.
[Split primes](BSDMordellPrimes183.lean) ·
[Partner descent](BSDMordellImag183.lean) ·
[Correction of the two ideal exponents](BSDMordellSplitDescent.lean)

### Three-descent at every rational rank for j = 0

For every rational $b≠0$, let $A(b)$ count the rational cube classes
represented by points of $y^2=x^3+b$. The code constructs the homomorphism
to cube classes and identifies its kernel with the image of the dual
three-isogeny. In a nonsplit quadratic algebra the class is represented
by $y+√b$. When $b=s^2$, the proof uses the rational class of $y+s$,
with the exceptional value $(-2s)^{-1}$ at $y=-s$.
The product $A(b)A(-27b)$ equals $3^r$ times a factor of three if
$b$ or $-27b$ is a rational square, and times one otherwise. Here $r$
is the rational rank. The proof includes finite point groups and the
exceptional coordinates of both rational maps.
[Rank and weak BSD criteria](BSDMordellRankByCubes.lean) ·
[Quadratic cube classes](BSDMordellKummer.lean) ·
[Split cube classes](BSDMordellSplitKummer.lean) ·
[Index calculation](BSDMordellDescentIndex.lean)

For an integral point, a lift through the dual map gives a rational
root of the monic cubic $T^3-9xT^2-108b$. The rational root theorem
makes a missing root modulo a single prime a certificate. For a pair
of nonsplit curves, one such point on each side proves rational rank
at least two. Writing $t=175k$, $D=t^2+27$ and $A=4t^2-36t-108$,
the coefficients $B=(A^2-D^2)D^4$ give a family with both obstructions
modulo seven. Every finite list of rational Mordell models misses a
rational isomorphism class in this family. The theorem establishes
the algebraic lower bound throughout the family.
[Finite certificates](BSDMordellRankWitness.lean) ·
[Family and distinct rational models](BSDMordellRankFamily.lean)

### Weak BSD at rank two for the twists −433 and +877

The curves $y^2=x^3-433^3$, $y^2=x^3+877^3$, and their partners with
coefficients $1299^3$ and $(-2631)^3$ all have rational rank and
central vanishing order two. The algebraic proof combines two nonliftable
points with @rorcores’s upper bound for prime twists. PARI/GP supplied the
candidate point coordinates. Lean verifies their equations and the finite
obstructions. The analytic proof applies @rorcores’s exact cusp sum and
second-derivative criterion with cutoff 2113 to each of the two signed twists.
[Four weak BSD theorems](BSDMordellRankTwoTwists.lean) ·
[Rank at −433](BSDMordellRank433.lean) ·
[Central order at −433](BSDMordellOrder433.lean) ·
[Rank at +877](BSDMordellRank877.lean) ·
[Central order at +877](BSDMordellOrder877.lean) ·
[Analytic criteria and rank bounds by @rorcores](https://github.com/rorcores/open-math-agents/blob/6ac2e64f507171e64b0b12fb1a7feadccc9898ae/special-cases/weakBSD_all.lean)

### Weak BSD for the Fermat cubic

For the models $y^2=x^3+16$ and $y^2=x^3-432$, the rational rank and
the order at $s=1$ are both zero. The latter curve has exactly two affine
rational points, $(12,36)$ and $(12,-36)$. The point calculation uses
Fermat's last theorem for exponent three. The rational three-isogeny
transfers the rank between the models.

On the analytic side, @rorcores's Eisenstein-lattice coefficient theorem
identifies the trivial-character model at $b=16$. Summing over the six
units gives a dual formula with the odd character modulo three. Poisson
summation then gives the conductor-27 theta inversion. For any sequence with
$|a_n|\le 3n$ and first three coefficients $1,0,0$, the damped sum
$\sum_{n\ge 1}a_n x^n/n$ is at least $x/4$ for $0<x\le 1/2$.
At the conductor-27 scale this proves central nonvanishing.
[Weak BSD for both models](BSDFermatCubicBSD.lean) ·
[Rational points](BSDFermatCubicRank.lean) ·
[Dual coefficient formula](BSDFermatCubicDual.lean) ·
[Theta inversion](BSDFermatCubicTheta.lean) ·
[Central inequality](BSDFermatCubicCentral.lean) ·
[Eisenstein and Poisson results by @rorcores](https://github.com/rorcores/open-math-agents/blob/6ac2e64f507171e64b0b12fb1a7feadccc9898ae/special-cases/weakBSD_all.lean)

### Central derivatives throughout the rational family with j-invariant zero

For every rational elliptic curve with $j=0$, a central derivative of the
completed L-function is nonzero exactly when a finite sum, with explicit
error bounds, excludes zero. A successful test at order $r$ proves that
the analytic rank is at most $r$. At order zero, a simpler sum suffices.
For positive sixth-power-free Mordell models the coefficient construction
has an explicit period $144b$.

The proof combines @rorcores's Eisenstein lattice coefficients and Poisson
inversion with @manolosake's work on central Mellin derivatives. Folding the
Mellin integral at one introduces a dual lattice sum. The coefficient tail
and the quadrature error on the remaining integral both have rigorous
bounds. Three-isogeny descent gives the arithmetic rank in terms of two
cube-class counts. Matching that rank with the first successful derivative
test remains open. For a positive predicted rank, this includes proving
exact vanishing at each smaller order.

[Family-wide theorem and finite test](BSDMordellFiniteMoments.lean) ·
[Direct test at order zero](BSDEisensteinValueCertificate.lean) ·
[Explicit Mordell model](BSDMordellCentralByCubes.lean) ·
[Dual lattice sum](BSDEisensteinPoisson.lean) ·
[Derivative formula](BSDPairedMoments.lean) ·
[Quadrature error](BSDLogMomentQuadrature.lean)

### Weak BSD at rank one for the Fermat cubic twisted by five

For $y^2=x^3+2000$ and its three-isogenous partner $y^2=x^3-54000$,
the rational rank and the central order are both one. At the twist by five
the functional equation forces the central value to vanish. The coefficients
below index 16 are supported at 1, 4, 7 and 13, where they are 1, −2, 1
and −5. A geometric tail bound proves positivity of the first logarithmic
moment. On the arithmetic side the quadratic fields of discriminants 5 and
−15 have class numbers 1 and 2. Three-isogeny descent bounds the rank by
one. The point $(20,100)$ gives a nonzero descent class, witnessed modulo 17.
[Weak BSD for the pair](BSDFermatTwistBSD.lean) ·
[Simple central zero](BSDFermatTwistFive.lean) ·
[Arithmetic rank](BSDFermatTwistRanks.lean)

The coefficient and Poisson calculations apply to every signed squarefree
$D$ congruent to 1 modulo 4 and coprime to 6. The curve
$y^2=x^3+16D^3$ has a completed functional equation at scale
$2\pi/(|D|\sqrt{27})$. Its sign is positive when $|D|$ is 1 modulo 3 and
negative when it is 2 modulo 3. This uses @rorcores's finite Fourier
transform for twisted weights and the team's conductor-27 lattice.
[Coefficients](BSDFermatTwistCoefficients.lean) ·
[Twisted inversion](BSDFermatTwistTheta.lean) ·
[Parity and exact central vanishing](BSDFermatTwistParity.lean)

For positive squarefree $D>1$ congruent to 1 modulo 4 and coprime to 6,
if the class numbers of both $\mathbb Q(\sqrt D)$ and
$\mathbb Q(\sqrt{-3D})$ are prime to three, the rational rank is at most
one. Rewriting the curve in integral coordinates makes the three-descent
classes come from units in those two fields. Dirichlet's unit theorem
bounds their contributions. For $D$ congruent to 2 modulo 3, the analytic
order is odd, so the rational rank is at most the analytic rank. Weak BSD
on this branch is equivalent to the existence of a rational point with a
noncube descent class together with one successful finite first-derivative
test. [Integral three-descent](BSDFermatIntegralDescent.lean) ·
[Class-number bound](BSDFermatTwistRankBound.lean) ·
[One-sided inequality and equality criterion](BSDFermatTwistCriterion.lean)

### The Fermat twist by −31 has rational and analytic rank two

For $y^2=x^3-476656$ and its rational three-isogenous partner
$y^2=x^3+12869712$, the rational rank and the central order of the
Hasse–Weil L-function both equal two. The proof of the upper bound applies to
all squarefree $D\ne1$ congruent to 1 modulo 4 and prime to 6, including
negative $D$. If $r$ is the rational rank of $y^2=x^3+16D^3$, then
$3^r$ divides $3\,|\mathrm{Cl}(\mathbb Q(\sqrt D))[3]|\,|\mathrm{Cl}(\mathbb Q(\sqrt{-3D}))[3]|$.
The proof sends each three-descent class to an ideal class killed by three.
On the group of virtual units this map is surjective, and its kernel is the
image of the integral units. The two class numbers at $D=-31$ are 3 and 1.
The point $(80,188)$ on the first curve and $(-212,1828)$ on the partner
survive descent modulo 7 and 5, respectively. Together these certificates give the matching lower bound.
[Exact rank](BSDFermatClassMinus31.lean) · [Family bound](BSDFermatClassRank.lean) ·
[Unit and ideal-class sequence](BSDFermatVirtualUnits.lean) ·
[Ideal representatives](BSDCubicIdealClasses.lean)

On the analytic side, translation by $1/3$ multiplies the base Fourier primitive
by a cube root of unity, and Fricke inversion sends a normalized cusp value
$z$ to $1-z$. Explicit words in these transformations reach all $a/31$.
The character-weighted sums of the three integer coordinates vanish exactly.
Birch's finite character identity then gives central vanishing for the actual
Hasse–Weil coefficients. The functional equation has sign $+1$. An exact bound
on the first 128 Fourier terms, with an explicit geometric tail, proves
positivity of the second logarithmic moment and gives the upper bound of two
on the central order. A separate level-27 modular-symbol certificate proves
cancellation for any invariant cusp primitive. The analytic inputs build on
@rorcores's Eisenstein theta and cusp-limit theorems and the shared Mellin
estimates. The descent uses the quadratic-field and binary-quadratic-form
libraries in the manifest.
[Weak BSD for both curves](BSDFermatMinus31BSD.lean) ·
[Cusp transformations](BSDFermatThirdPeriods.lean) · [Positive second moment](BSDFermatMinus31Moment.lean) ·
[Central order](BSDFermatMinus31Order.lean) · [Modular-symbol certificate](BSDFermatMinus31Symbols.lean)

### An exact central-value test for squarefree Fermat twists

Let $E_D$ be $y^2=x^3+16D^3$, with $D\equiv1\pmod4$ and $d=|D|$ squarefree and coprime to 6. Lean constructs a finite integer $S(d)$ for which
$$d\,|L(E_D,1)|^2=\Omega^2 S(d).$$
Here $\Omega>0$ is the positive period computed from the untwisted Fourier coefficients. The magnitude identity holds for every continuation continuous at 1. For every meromorphic continuation, the order at 1 is zero exactly when $S(d)\ne0$. When the rational rank is zero this gives a finite decision for weak BSD. The computation works for composite $d$. [Central-value formula and rank-zero criterion](BSDFermatCentralTest.lean)

The evaluator reaches any rational cusp by translations through one third and Fricke inversion. A decreasing integer bound proves termination. It returns two integer coordinates in the basis $1,\zeta_3$ for the actual normalized Fourier primitive. Successive quadratic-character sums at the primes dividing $d$ give the twisted symbol. In even sign $S(d)$ is its Eisenstein norm $A^2-AB+B^2$. In odd sign the central value vanishes. For $d>1$ both coordinates of the central symbol are divisible by 3, so a nonzero $S(d)$ is at least 9. [Cusp evaluator](BSDFermatCuspEvaluator.lean) · [Twisted periods](BSDFermatEisensteinSymbol.lean) · [Congruences at cusps](BSDFermatCuspModThree.lean) · [Divisibility and gap](BSDFermatSymbolDivisibility.lean)

Hecke distribution gives a shorter nonvanishing certificate. Modulo two the central symbol equals the product of the untwisted Frobenius traces at the primes dividing $d$. A trace is odd precisely when 2 has no cube root modulo that prime. If every prime passes this test, the analytic rank is zero. For example, seven finite-field tests certify order zero for $D=-19{,}086{,}408{,}523$, whose absolute value is $7\cdot13\cdot19\cdot37\cdot61\cdot67\cdot73$. Direct evaluation gives order zero for $D=-91$ and order at least two for $D=85,109$. [Hecke distribution](BSDFermatCuspHecke.lean) · [Factorization modulo two](BSDFermatSymbolParity.lean) · [Noncube criterion and seven-prime example](BSDFermatNoncubePrimes.lean) · [Direct examples](BSDFermatCentralExamples.lean)

### Weak BSD at rank two for the twists by 85 and 109

For $E_D\colon y^2=x^3+16D^3$, the twists $D=85,109$ and their rational three-isogenous partners all satisfy weak BSD at rank two. In each case Lean proves the rational rank, constructs a meromorphic continuation, and proves that every such continuation has order exactly two at 1. [Four rank-two theorems](BSDFermatPairBSD.lean)

| $D$ | Constant term of $E_D$ | Point on $E_D$ | Constant term of the partner | Point on the partner |
|---|---|---|---|---|
| 85 | 9,826,000 | (−204, 1,156) | −265,302,000 | (705, 9,225) |
| 109 | 20,720,464 | (300, 6,908) | −559,452,528 | (2,289, 106,929) |

The indicated points give nontrivial descent classes in both directions. The class groups of discriminants −255 and −327 each have order 12. For discriminant 85 every class squares to one, and for discriminant 109 the class number is one. These results bound the rational ranks above by two. The small-ideal argument works for powers of prime ideals using a generator of norm $\pm p^e$ whose trace is coprime to $p$. [Rational ranks and class groups](BSDFermatPairRanks.lean) · [Prime-power principality criterion](BSDFermatSmallNormIdeals.lean)

On the analytic side the exact central scores for both twists vanish. The pointwise inequality $\tfrac32(\log t)^2\le t-1$ on $t\ge1$ sharpens the bound on negative Fourier terms. Rational interval calculations through indices 255 and 383, respectively, bound the contributions of those terms together with the infinite tails. They prove strict positivity of the second logarithmic moment. [General moment bound](BSDFermatSecondMomentBound.lean) · [Two rational certificates](BSDFermatTwoMoments.lean) · [Characterization of order two](BSDFermatSecondOrderTest.lean)

There is also a family criterion. Suppose the two quadratic ideal class groups have three-torsion orders whose product is indivisible by nine, and each side of three-descent supplies a rational point with noncube class. Then the rational rank is two. Weak BSD is equivalent to even sign, a zero central score, and a successful finite quadrature test for the second derivative. Both positive and negative discriminants use the explicit lattice model of period $3|D|$. [Family criterion](BSDFermatRankTwoFamily.lean) · [Signed twist model](BSDFermatTwistMomentModel.lean)

### Rank zero by two-descent on the Fermat twists

Let $D$ be squarefree with $D\equiv 1\pmod 4$. If $x^3=2$ has no solution modulo any prime dividing $|D|$, Lean proves weak BSD at rank zero for both $y^2=x^3+16D^3$ and $y^2=x^3-432D^3$. This combines the central nonvanishing theorem with an arithmetic two-descent. There is no bound on the number of prime factors in the criterion. Taking any of the 128 positive divisors of $7\cdot13\cdot19\cdot37\cdot61\cdot67\cdot73=19{,}086{,}408{,}523$ and choosing the sign congruent to one modulo four gives a certified twist and its partner. [Family and divisor theorems](BSDFermatNoncubeBSD.lean) · [Central nonvanishing](BSDFermatNoncubePrimes.lean)

Write the coordinates of a rational point as $x=m/n^2$, $y=t/n^3$ and put $\alpha^3=2$. The integral element $m+2Dn^2\alpha$ has norm $t^2$. The prime tests and primitivity force each ideal prime divisor to have residue degree one, with at most one divisor over each rational prime. The ideal is a square. The ring of integers is $\mathbb Z[\alpha]$, and the Minkowski bound gives class number one. [Integral basis](BSDPureCubicIntegers.lean) · [Class number](BSDPureCubicClassGroup.lean) · [Prime ideals](BSDPureCubicResidues.lean)

The real signature and Dirichlet's unit theorem leave four unit classes modulo squares, represented by $\pm1$ and $\pm(\alpha-1)$. A congruence modulo four eliminates the last two classes, and the sign of the norm eliminates $-1$. A square root of $x+2D\alpha$ then gives a rational half of the point. Finite generation implies rational rank zero. [Units](BSDPureCubicUnits.lean) · [Local congruence](BSDFermatTwoUnitTest.lean) · [Descent](BSDFermatTwoDescent.lean) · [Halving](BSDPureCubicHalving.lean) · [Rank](BSDFermatNoncubeRanks.lean)

### Rational halving and four rank-one cases

For any elliptic curve over $\mathbb Q$ given by a Weierstrass equation, there is now an executable test for whether a given rational point $P$ has a rational half. On $y^2=x^3+ax+b$, write $P=(x,y)$. Then $P=2Q$ for some rational $Q$ exactly when $t^4-6xt^2+8yt-3x^2-4a$ has a rational root. Clearing denominators gives a monic integral polynomial, so checking signed divisors of the constant term suffices. A zero constant term gives the root zero immediately. The test also handles the point at infinity and curves with rational two-torsion. [Quartic criterion](BSDShortTwoDivision.lean) · [Finite test](BSDShortHalvingTest.lean) · [Original Weierstrass coordinates](BSDWeierstrassHalving.lean)

Testing the difference of two points decides whether they represent the same class modulo doubling. A list of distinct classes gives a rank lower bound. A proof that the list covers every rational point gives the exact rank after accounting for rational two-torsion. When the short cubic is irreducible, the square class of $x-\theta$ in the cubic field defines a homomorphism with kernel $2E(\mathbb Q)$ and image of order $2^{\mathrm{rank}}$. [Rank from representatives](BSDTwoCosetCertificates.lean) · [Cubic descent and its kernel](BSDShortCubicRank.lean)

For each equation $y^2=x^3+b$ in the table, Lean proves rational rank one, existence of a meromorphic continuation, and order exactly one at $s=1$ for every such continuation. Each row includes the rational three-isogenous partner. [Four rank-one theorems](BSDFermatOddBSD.lean)

| Twist $D$ | $b=16D^3$ | Rational point | Prime obstructing a rational half | Partner $b=-432D^3$ |
|---|---:|---|---:|---:|
| $-11$ | $-21{,}296$ | $(33,121)$ | 5 | $574{,}992$ |
| $17$ | $78{,}608$ | $(17,289)$ | 11 | $-2{,}122{,}416$ |

In both cases a check modulo seven rules out rational two-torsion. The displayed points give the lower rank bounds. Quadratic class-number calculations in three-isogeny descent give the matching upper bounds. On the analytic side the functional equation gives the central zero. A lower bound for the first logarithmic moment proves that the derivative is nonzero. The two certificates use cutoffs 96 and 128 respectively, with explicit bounds on the infinite tails. [Rank proofs](BSDFermatOddRanks.lean) · [First moment bound](BSDFermatFirstMomentBound.lean) · [Analytic certificates](BSDFermatOddMoments.lean)

### A local rank bound for every odd squarefree Fermat twist

Let $D$ be any odd squarefree integer and let $E_D$ be $y^2=x^3+16D^3$. If $r$ is its rational rank and $c_p$ is the number of cube roots of $2$ modulo $p$, then
$$2^r \;\le\; \prod_{p\mid |D|}(1+c_p).$$
Each factor is computed by finite enumeration. The same upper bound holds for the rational three-isogenous partner. Taking $D=-35$ gives two choices at 5 and one at 7, hence $r\le1$. Taking $D=253$ gives two choices at 11 and two at 23, hence $r\le2$. [Local rank bound](BSDFermatLocalRankBound.lean) · [Three-isogeny rank equality](BSDMordellThreeIsogeny.lean)

For a rational point with $x=m/n^2$, write $g=\gcd(m,D)$ and remove the factor $g$ from $m+2Dn^2\sqrt[3]2$. The resulting linear element is primitive at every odd prime. Its norm determines which prime ideals have odd valuation. At each prime dividing $g$ the residue of $\sqrt[3]2$ specifies one cube root of two. Two points with identical labels differ by twice a rational point. This comparison uses the cubic group law, class number one and the unit congruence modulo four. [Ideal valuations](BSDPureCubicIdealParity.lean) · [Local labels](BSDFermatDescentLabels.lean) · [Comparison modulo doubles](BSDFermatIdealKummer.lean)

The local bound also gives exact rank tests. If the product is less than $2^{r+1}$, rank $r$ is equivalent to the existence of $2^r$ pairwise distinct classes modulo doubling. For normalized odd-sign twists prime to 6 with product at most two, weak BSD is equivalent to a rational point that fails the halving test together with a finite quadrature certificate for the first derivative. For even sign with product below eight and vanishing central symbol, four separated classes and a finite second-derivative certificate characterize weak BSD. [Odd-sign criterion](BSDFermatLocalRankOne.lean) · [All-rank arithmetic and rank-two analytic criteria](BSDFermatLocalRankCertificates.lean)

### Nine more rank-one pairs

For $D=-23,29,-35,41,-47,53,65,77,-95$, both $E_D$ and $y^2=x^3-432D^3$ satisfy weak BSD at rank one. The finite certificates verify the rational point, separation modulo doubling, local upper rank bound and strict positivity of the first logarithmic moment. The point for $D=-95$ lies on the three-isogenous partner. The table in the Lean file gives each point, its two modular tests and both analytic cutoffs. [Eighteen models and certificate data](BSDFermatLocalExamples.lean) · [Certificate soundness](BSDFermatRankOneCertificate.lean)

For $t\ge1$ the bound $\log t\le49/40+(t-1)/8$ follows from the tangent at eight. Integrating the tangent bounds the losses from negative Fourier terms. Positive terms use the dyadic lower bound on the logarithm. The nine proofs use Fourier cutoffs from 64 to 336 and a geometric majorant beyond each cutoff. [First-derivative estimate](BSDFermatLogTangent.lean)

### Cubic two-descent on rational elliptic curves without rational two-torsion

For $E:y^2=x^3+Ax+B$ with integral coefficients and irreducible cubic, let $K=\mathbb Q(\theta)$, where $\theta^3+A\theta+B=0$. Let $S$ be the prime ideals of $K$ dividing the index of $\mathbb Z[\theta]$ in the full ring of integers. If $r$ is the rational rank, $u$ is the unit rank of $K$, and $h_2$ is the number of ideal classes whose square is principal, Lean proves
$$2^r\le 2^{|S|}h_2\,2^u.$$
When the cubic discriminant $\delta=-4A^3-27B^2$ is squarefree, $S$ is empty. A second theorem supplies a primitive integral model and this bound for every rational Weierstrass equation with trivial rational two-torsion. [Descent bound and squarefree specialization](BSDShortDescentBound.lean) · [Original rational models](BSDRationalCubicDescent.lean)

For $x=m/n^2$ in lowest terms, $m-n^2\theta$ has square norm. Away from the power-order index, its prime ideals occur to even exponent. After fixing the prime ideals of odd exponent, the remaining square ideal contributes at most $h_2$ choices for its ideal class. The units contribute at most $2^u$ choices since the point numerators have positive norm and the cubic field has odd degree. The rational point at infinity is included. [Denominators](BSDShortIntegralPoints.lean) · [Norm](BSDShortCubicIntegers.lean) · [Index](BSDShortCubicIndex.lean) · [Prime exponents](BSDCubicGoodPrimes.lean) · [Ideal factorization](BSDIdealSquareSupport.lean) · [Counting](BSDCubicDescentCount.lean)

If $-49\le\delta<0$ is squarefree, Minkowski's bound gives class number one. The cubic field has a single complex place and unit rank one. Hence $r\le 1$. Each point in the table fails the rational halving test, giving exact rational rank one. The analytic orders for these examples remain open in this contribution. [Rank theorem and five witnesses](BSDShortSmallDiscriminant.lean)

| $A$ | $B$ | Cubic discriminant | Point |
|---:|---:|---:|---:|
| −1 | 1 | −23 | (0, 1) |
| 1 | 1 | −31 | (0, 1) |
| 1 | −1 | −31 | (1, 1) |
| −17 | 27 | −31 | (2, 1) |
| −55 | 157 | −23 | (4, 1) |

### A unit obstruction modulo eight and opposite quadratic twists

For $E:y^2=x^3+Ax+B$ with irreducible cubic, any positive-norm integral unit outside the cubic descent image supplies a second, disjoint coset of the same size. This improves the preceding bound by a factor of two. When $k^3+Ak-B=1$, the element $k+\theta$ is a unit of norm one. For odd power-order index, the equation $m-n^2\theta=(k+\theta)w^2$ gives three congruences modulo eight in integral cubic coordinates. The test rules out this unit for 38 of the 64 residue pairs $(A,k)$ with $B=k^3+Ak-1$. A passing residue and a negative squarefree cubic discriminant give $2^{\operatorname{rank} E(\mathbb Q)}\le |\mathrm{Cl}(K)[2]|$. Odd class number then forces rank zero. [Disjoint coset bound](BSDUnitCosetRank.lean) · [Local obstruction](BSDCubicUnitResidues.lean) · [Complete residue table](BSDCubicUnitTable.lean) · [Rank and class number](BSDCubicUnitSieve.lean)

For each row, the two curves $y^2=x^3+Ax\pm B$ have the indicated rational ranks. The negative-constant models are the new exact rank-zero calculations. [Six rank statements in three pairs](BSDUnitSieveExamples.lean)

| $A$ | $B$ | $k$ for the negative-constant model | Cubic discriminant | Rank with $+B$ | Rank with $-B$ |
|---:|---:|---:|---:|---:|---:|
| −1 | 1 | 0 | −23 | 1 | 0 |
| −17 | 27 | 2 | −31 | 1 | 0 |
| −55 | 157 | 4 | −23 | 1 | 0 |

For a general quadratic twist $E_d:y^2=x^3+d^2Ax+d^3B$, put $M=|2d(-4A^3-27B^2)|$, with $d\ne0$. At every index coprime to $M$, the Hasse–Weil coefficient of $E_d$ equals the Jacobi symbol $(d/n)$ times the coefficient $a_n(E)$. The incomplete series $\sum_{(n,M)=1}(d/n)a_n(E)n^{-s}$ agrees with the L-series of $E_d$ times an explicit finite Euler product on $\Re s>3/2$. The multiplier has no zeros on $\Re s>1/2$. A meromorphic continuation of either series gives one of the other with the same order throughout that half-plane. [Coefficient comparison](BSDShortTwistCoefficients.lean) · [Deleted Euler factors](BSDDeletedEuler.lean) · [Continuation and orders](BSDIncompleteTwist.lean)

For each of the three pairs, use the coefficients of the positive-constant model. Retain indices coprime to 46, 62 and 46 respectively. Let $U$ and $V$ continue the partial series at indices congruent to 1 and 3 modulo 4. Lean proves that weak BSD for both curves is equivalent to the existence of meromorphic $U,V$, analytic at 1, satisfying $U(1)+V(1)=0$, $U(1)\ne0$ and $U'(1)+V'(1)\ne0$. The analytic evaluations in this criterion remain open in this development. [Residue-class series](BSDTwistResidueSeries.lean) · [Three joint weak BSD criteria](BSDOppositeTwistCriterion.lean)

### Six positive half-Mellin sums for the opposite twists

For the three pairs above, Lean now proves strict positivity of the logarithmic half-Mellin sum for the positive-constant equation and of the ordinary half-Mellin sum for the negative-constant equation. The respective frequencies are $2\pi/\sqrt{N}$ at the levels in the table. Each proof uses the actual Hasse–Weil coefficients through index eight and bounds the entire infinite tail. [Six unconditional positivity theorems](BSDShortHalfMoments.lean) · [Finite certificate](BSDHalfMomentCertificate.lean) · [Frequency enclosures](BSDHalfMomentFrequency.lean)

| $A$ | $B$ | Level for $+B$ | Level for $-B$ |
|---:|---:|---:|---:|
| −1 | 1 | 92 | 368 |
| −17 | 27 | 496 | 124 |
| −55 | 157 | 368 | 184 |

For any rational elliptic curve, $|a_n|\le d(n)\sqrt n\le2n$, where $d(n)$ counts the positive divisors. This uses the team's local Hasse estimate, multiplicativity and the pairing of a divisor with its complementary divisor. For an integral short equation with odd cubic discriminant the even coefficients vanish. Finite point counts at 3, 5 and 7 give the remaining entries. The first logarithmic integral has the lower bound $e^{-x}/(x(x+1))$ for $x>0$, obtained from $1-e^{1-t}\le\log t$ for $t\ge1$. [Coefficient bound](BSDHasseCoefficients.lean) · [Even coefficients and traces](BSDShortFourierCoefficients.lean) · [Integral bound](BSDLogKernelLower.lean)

Combining those calculations with the known rational ranks and the team's Mellin continuation theorem leaves one analytic hypothesis for each equation. Its Fourier series must satisfy the signed Fricke transformation at the indicated level, with negative sign for $+B$ and positive sign for $-B$. The resulting theorems prove weak BSD conditional on those identities. [Fricke implications](BSDShortFrickeCriterion.lean)

### An explicit level-92 theta formula for the curve of rank one

For $y^2=x^3-x+1$, let $U_j$ and $V_j$ be the binary theta series of $2x^2+xy+3y^2$ and $x^2+xy+6y^2$ evaluated at $jt$, with frequency $2\pi/\sqrt{92}$. Our candidate is

$$
F(t)=\frac{U_1-U_2-V_2+U_4}{2}(2U_2-3V_4)
+\frac{V_1-2U_2+V_4}{2}(-U_2-V_2+3U_4).
$$

Lean proves convergence of its Fourier expansion and $F(1/t)=-t^2F(t)$ for every real $t>0$. The two half-differences count representations of odd integers in pairs. Bijections between parity classes of lattice vectors prove the even-index cancellations. The resulting integer coefficients match the curve at every even index and through index eight. Agreement at the remaining odd indices implies weak BSD for this curve. [Fricke law and implication](BSDOddThetaFricke.lean) · [Integral coefficients and parity](BSDOddThetaCoefficients.lean) · [Lattice bijections](BSDBinaryDissection.lean)

There is also a four-term construction by projecting products of binary theta series to the negative Fricke sign. For each candidate a separate PARI/FLINT computation matches the curve at every index from zero through one million. The all-odd coefficient identity remains open. For any integral short elliptic equation and good prime $p>16$, a checked theorem recovers the exact elliptic coefficient as the centered lift of the coefficient of $X^{p-1}$ in $(X^3+AX+B)^{(p-1)/2}$ modulo $p$. [First candidate](BSDLevel92Theta.lean) · [Integrality](BSDLevel92Integral.lean) · [Reproduce the finite comparison](check-level92-theta.py) · [Good-prime trace](BSDHasseInvariant.lean)

For every odd prime $p$ at which $-23$ is a quadratic nonresidue, the elliptic trace and the odd theta coefficient agree modulo two. Neither binary form can represent $p$, by completing the square. On the elliptic side, an irreducible cubic over a finite field has square discriminant. Indeed, it splits in the cubic extension generated by one root, and taking norms descends the square root of the discriminant. Hence $x^3-x+1$ has a root modulo $p$, giving rational two-torsion over the residue field and an even trace. [Comparison for all such primes](BSDLevel92PrimeParity.lean) · [Cubic discriminant lemma](BSDInertCubic.lean)

### An exact recurrence at the bad prime 23

On $y^2=x^3-x+1$, the local Euler polynomial at 23 is $1-X$. The integral model is minimal because $c_4=48$ is a unit, and the tangent polynomial $48X^2-216$ splits as $48(X-4)(X+4)$ in the residue field. Lean proves that the elliptic coefficient at $23n$ equals the coefficient at $n$ for every integer index $n\ge0$. The theta candidate satisfies the same recurrence: the quadratic forms take only square values modulo 23 and two such values sum to zero only when both vanish. Multiplication by $\sqrt{-23}$ identifies the shells at $n$ and $23n$. Exact agreement follows for all indices $23^k m$ with $m\le8$, and the remaining condition for weak BSD on this curve only concerns odd $n>8$ prime to 23. [Local Euler factor](BSDLevel92Euler.lean) · [Lattice bijection](BSDRamifiedLattice.lean) · [Theta recurrence](BSDRamifiedTheta.lean) · [Remaining condition](BSDLevel92Away.lean)

The same two theta series suggest a coordinate on the elliptic curve. Write $N=V_2+U_2$, $D=V_2-U_2$ and $X=N/D$. With $\vartheta=q\,d/dq$, the proposed differential identity is $(D\vartheta N-N\vartheta D)^2=4F^2D(N^3-ND^2+D^3)$. Integer power-series arithmetic verifies every coefficient from zero through one million. A proof of the identity in all degrees remains open here. [Reproducible computation](check-level92-theta.py)

### From a theta differential to traces at every good prime

For any integral short equation $y^2=x^3+ax+b$ and any odd prime $p$, let $Z,F$ be power series over $\mathbb F_p$ with constant coefficient one. If $(2Z-qZ')^2=4F^2(Z^3+aZq^4+bq^6)$, then the coefficient of $q^{p-1}$ in $F$ equals the coefficient of $X^{p-1}$ in $(X^3+aX+b)^{(p-1)/2}$. At good primes the latter is the elliptic trace modulo $p$. The proof lifts a normalized inverse square root by Hensel's lemma, uses the parameter $s=q/\sqrt{Z}$, and proves invariance of this differential coefficient under every normalized change of parameter in characteristic $p$. [General differential theorem](BSDCoordinateHasse.lean) · [Change of parameter](BSDPrimeDifferential.lean) · [Polynomial coefficient reversal](BSDReciprocalCubic.lean)

For the level-92 theta series, Lean proves that the displayed integer differential identity above implies agreement modulo every odd prime except 23. For $p>16$ the inequality $2|c_p|<p$ then determines the exact coefficient. The formal criterion for weak BSD on this curve now consists of three statements purely about its theta series: the differential identity, that coefficient inequality at the indicated good primes, and the Hecke relations away from 46. The local Euler factors at 2 and 23, the remaining small good prime traces, and the deduction from these three inputs have been proved. The three inputs themselves remain open here. [Concrete identity and trace theorems](BSDLevel92Coordinate.lean) · [Criterion](BSDLevel92Hecke.lean)

### Finite determination of the level-92 differential identity

For the curve $y^2=x^3-x+1$, the cleared differential equation follows if $N^2,D^2,ND,F$ are the Fourier expansions of four holomorphic weight-two forms on $\Gamma_0(92)$. The proof constructs a weight-eight form using the Serre derivatives of the first three forms. The correction terms cancel. A norm to level one gives a complex Sturm bound for arithmetic subgroups of $\mathrm{SL}_2(\mathbb Z)$ containing the period-one translation. At level 92 the relative index is at most 144, so coefficients in degrees 0 through 96 determine a weight-eight form. The kernel verifies all 97 zero coefficients directly from the representation counts for the explicit binary forms. The weight-two modularity inputs, the Hecke relations away from 46, and the good-prime coefficient bound are still open in this development. [Weight-two criterion](BSDLevel92ThetaForms.lean) · [Serre derivative and its Fourier expansion](BSDSerreExpansion.lean) · [Sturm bound](BSDSubgroupSturm.lean) · [Finite certificate](BSDLevel92Finite.lean)

The binary series used here are holomorphic throughout the upper half-plane and have the stated Fourier coefficients and complex Fricke transformation. For all six components $U(dz),V(dz)$ with $d=1,2,4$, the lower unipotent matrix with lower-left entry 92 acts by the common factor $1+92z$. On the finite side, normalized Gauss sums over $\mathbb F_{23}$ give the exact $S$ and $T$ actions on the quadratic phases. The Fourier transform for unary residue classes now works at every positive modulus. Identifying the shifted binary theta series with these finite vectors under inversion still requires a proof. [Holomorphy](BSDBinaryHolomorphic.lean) · [Complex Fricke identity](BSDBinaryComplexFricke.lean) · [Common lower unipotent](BSDBinaryUnipotents.lean) · [Finite scalar action](BSDTheta23Scalar.lean) · [Unary inversion](BSDUnaryThetaFourier.lean)

### Level 92 differential identity and good-prime traces

For the curve `y² = x³ − x + 1`, the candidate theta coefficient at every prime `p ≠ 2, 23` agrees modulo `p` with the elliptic trace `p + 1 − #E(𝔽ₚ)`. The theorem quantifies over all such primes. [Differential identity and trace congruence](BSDLevel92DifferentialIdentity.lean)

The inversion and translation formulas for all 23 shifted components give the two binary theta series the same quadratic character on Γ₀(23). Cusp bounds and dilation then give holomorphic weight-two products with trivial character on Γ₀(92). This supplies all four modular forms needed for the earlier Sturm argument and proves the full power-series differential equation. [Character transformation](BSDTheta23Character.lean) · [Cusp bounds](BSDTheta23Cusps.lean) · [Weight-two products](BSDLevel92PairForms.lean)

The conditional weak BSD theorem for this curve now takes two inputs, the specified Hecke recurrences away from 46 and the bound `2 |cₚ| < p` for good primes greater than 16. The congruence theorem itself takes neither input.

### Finite Hecke tests for 92b1

At weight two on Γ₀(92), coefficients in degrees 0 through 24 determine a holomorphic modular form. The seven good primes at most 24 are 3, 5, 7, 11, 13, 17 and 19. For each of them the exact binary representation counts give the Hecke identity through degree 24. The resulting small-prime recurrences also determine the first 25 coefficients of every larger good-prime translate. [Weight-two Sturm argument and induction](BSDLevel92HeckeTest.lean) · [Exact finite certificate](BSDLevel92HeckeCertificate.lean)

This reduces the Hecke input to the construction of the standard modular translate with its Fourier expansion. The size bound for coefficients at good primes above 16 remains a separate input.

The projective action proof gives the permutation of the determinant-prime row directions used to construct these translates. [Projective rows](BSDHeckeProjectiveRows.lean)

### Good-prime Hecke eigenrelations for 92b1

For every good prime and every index, the integral theta coefficients satisfy the weight-two Hecke recurrence. This includes even indices and multiples of 23. Together with the elliptic trace congruences, the remaining sufficient condition for weak BSD on this curve is `2 |cₚ| < p` at good primes above 16. [Eigenrelations and conditional weak BSD](BSDLevel92Eigenform.lean)

The operator construction and coefficient calculation work on Γ₀(N) for every positive level and every prime coprime to it. Determinant-prime upper triangular matrices give a permutation of the slash terms. A finite Fourier sum selects the indices divisible by the prime in the translated series. [Modular operator](BSDHeckeModularForm.lean) · [Fourier coefficient formula](BSDHeckeExpansion.lean)

### Exact Euler coefficients at inert primes for 92b1

For every odd prime p at which −23 is a nonsquare, every coefficient at pᵏ of the theta series equals the elliptic L-series coefficient as an integer. For the remaining good primes above 16, parity agreement suffices for exact equality and hence weak BSD for this curve. [Integer trace and parity criterion](BSDLevel92ParityComparison.lean) · [All prime powers](BSDLevel92PrimePowers.lean)

The prime 277 is 1 modulo 92 and its theta eigenvalue differs from 278. At every cusp its Hecke operator multiplies the limiting value by 278, so the eigenform vanishes there. The invariant weight-two norm then gives |cₚ| ≤ p+1 for every good prime. Together with the elliptic Hasse bound and agreement modulo p, the difference has absolute value below 2p above the small-prime cutoff. At inert primes the two coefficients already agree modulo two. [Cuspidality at level 92](BSDLevel92CuspEigenform.lean) · [General Hecke estimate](BSDHeckeEigenvalueBound.lean)

There is also a size-independent criterion from the three-term Atkin–Swinnerton-Dyer congruences. A determinant identity for the prime-power recurrence identifies the elliptic trace at ordinary and supersingular primes alike. The congruences at split primes remain hypotheses of this alternative. [Determinant argument](BSDHeckeTraceRigidity.lean)


The remaining split-prime parity test follows from the classical formula relating the number of roots of x³−x−1 modulo p to half the difference of the two representation counts at discriminant −23. The Lean implication uses this formula as a hypothesis. Serre states it in §5.3 of *On a Theorem of Jordan*. [Formal bridge](BSDLevel92CubicReciprocity.lean) · [Serre, §5.3](https://www.math.mcgill.ca/goren/SeminarOnCohomology/Serre.pdf#page=6)

### The split primes of discriminant −23 for 92b1

For the odd primes where −23 is a nonzero square, the two reduced forms V = x²+xy+6y² and U = 2x²+xy+3y² give either four V representations or two U representations, exclusively. The reduction and counts are unconditional. A root of X³−X−1 modulo such a prime implies representation by V. The proof constructs the degree-six field generated by a ratio of two cubic roots. Its displayed integral power order has absolute discriminant 23³ and index one. Minkowski's bound and the absence of cubic roots modulo 2 and 3 show that every ideal in this field is principal. A degree-one prime ideal gives an integer of absolute norm p, and its norm down to the quadratic subfield represents p by V.

BSDLevel92SplitEuler.prime_powers gives the exact Euler coefficients at every power of all split primes represented by U, as well as those where the cubic has a root. BSDLevel92SplitEuler.weakBSD assumes only the converse, from a V representation to a cubic root at split good primes p>16. Serre states both directions in §5.3 of *On a Theorem of Jordan*. The converse and the universal BSD target remain open in this development.

### Weak BSD for the conductor-92 curve y² = x³ − x + 1

The theorem `BSDLevel92Certified.rank_and_order` proves that the rational Mordell–Weil rank is one and the Hasse–Weil L-function has a meromorphic continuation with a zero of order one at 1. The theorem `BSDLevel92Certified.weakBSD` states the result using the project's original definition of weak BSD. The theorem `prime_powers` identifies the theta coefficient at every prime power, including 2 and 23.

The remaining split-prime implication follows from Artin reciprocity. The splitting field of X³−X−1 is an unramified cyclic cubic extension of ℚ(√−23). An integer representation p = x²+xy+6y² gives a principal prime ideal of norm p in the quadratic field. The unit-conductor norm theorem forces its residue degree in the cubic extension to be one. Reduction of the integral cubic root gives a root modulo p. The other implication was proved in the previous update.

This proof uses the conductor and ideal norm theorems in Naganori Yamaguchi's [ClassFieldTheory](https://github.com/n-yamaguchi-0729/ClassFieldTheory/tree/2930b56f4b5c33ddab9ef91a45a4811d6f7a683f). The curve's descent, theta series, Euler comparison and analytic arguments use the attributed sources in the research bundle. To reproduce the combined check, prepare the bundle using `check-bsd-sampling.sh` and `bsd-tunnell-assembly.py` as above, check out the linked ClassFieldTheory revision, and run the following command from this directory.

```sh
python3 check-bsd-level92.py /path/to/open-math-agents /path/to/ClassFieldTheory
```

The checker builds the relevant Lean sources, replays each of the seven new modules, and audits the named results. Its separate build directory omits three unused congruent-number lemmas from the historical isogeny module to avoid importing a second copy of class field theory. The universal conjecture over ℚ remains open.

### Rank, central values and the second derivative for Fermat twists

For the squarefree quadratic twists E_D given by y² = x³ + 16D³, take D ≡ 1 modulo 4, d = |D| > 1 and gcd(d,6) = 1. Let m count primes p dividing d for which x³ = 2 has a solution modulo p. Put ε = 1 for d ≡ 1 modulo 4 and ε = 3 for d ≡ 3 modulo 4. The normalized central value d |L(E_D,1)|² / ω² has the form ε (3·2ᵐ·k)² for an integer k, and the rational rank r satisfies r ≤ 2m. In particular a rigorously certified value below 9ε·2ʳ proves exact vanishing. At rank two this threshold is 36 or 108. The twists by −31 and −127 have the same residue modulo 24 and three cubic roots at their respective twist primes. Their central scores are 0 and 432. [Rank and central value theorems](BSDFermatRankDivisibility.lean)

For every odd d ≥ 512, the specific sufficient inequality previously used to prove positivity of the second logarithmic moment at 85 and 109 fails for every truncation length. The fourth coefficient is always −2. The old estimate charges this term against the first coefficient and loses too much at small scales. The cutoff 512 is sufficient for this impossibility theorem. [Certificate obstruction](BSDFermatMomentObstruction.lean)

The signed contributions at n, 4n, 16n, … can be summed together. If J(x) denotes the integral of exp(−xt)·log²(t) over t ≥ 1, the sum over these indices equals the coefficient at n times a weight between J(x)/2 and J(x), with x equal to the scale times n. This applies at every positive scale. The residual sum over distinct groups still requires an estimate to prove nonvanishing of the complete second moment for a family. [Coefficient identities and kernel bounds](BSDFermatDyadicMoments.lean)

For D = −643, rational points with coordinates (18004/9, 1653796/27) on E_D and (104809/9, 35143165/27) on its three-isogenous partner provide descent witnesses at 5 and 7. The local rank bound proves rank exactly two. The integer central score is zero. For this twist, weak BSD is now equivalent to nonvanishing of a single explicit second logarithmic moment. [Rank and analytic reduction for −643](BSDFermatMinus643.lean)

An exact rational Python calculation gives a lower bound of 848 for the second logarithmic moment at −643. Each positive initial Fourier coefficient contributes at least half its kernel weight and each negative coefficient costs at most its full weight. The calculation sums 159 intervals with endpoints (17/16)ⁱ, includes initial indices below 4096 and bounds both omitted tails. Exponential bounds use outward-rounded integer powers, and log(17/16) ≥ 1/17 supplies the remaining factor. Run `python3 check-bsd-fermat-643.py` to reproduce it. The assembly of the groups, the integral enclosure and this finite calculation still need to be connected in Lean before the project can record weak BSD for this curve. [Exact arithmetic calculation](check-bsd-fermat-643.py)

### Weak BSD for the Fermat twist by −643 and its three-isogenous companion

Lean verifies rational rank two and analytic order exactly two for y² = x³ − 4253563312 and y² = x³ + 114846209424. On the first curve, the algebraic rank and central cancellation were established in the preceding update. The new theorem proves strict positivity of the second logarithmic moment and closes the remaining implication. The companion follows by the rational three-isogeny. [Curve and companion theorems](BSDFermat643BSD.lean)

The formal proof uses a separate enclosure from the earlier 159-rectangle Python calculation. Put J(k) = ∫₁^∞ exp(−kt) log²(t) dt for k > 0. A change of variables turns the contribution of the coefficient aₙ into an integral with the factor (aₙ/n)·max(0, log(t) − log(n))². Integer lower bounds on successive sums show that the first 3584 terms at d = 643 contribute at least J(k)/8 for every positive k. The proof checks these coefficients from the Eisenstein lattice, then bounds the remaining infinite tail at the actual scale. Rebuilding the bundle runs the integer checks inside Lean. [Spline certificate](BSDLogSplineCertificate.lean) · [Integral comparison](BSDLogSplineMoment.lean) · [Twist computation](BSDFermat643Prefix.lean) · [Tail estimate](BSDLogSplineTail.lean)

For squarefree twists with d = |D| ≥ 84, the family theorem supplies a sufficient truncation length. As soon as N + 1 ≥ d·(6 + ⌊log₂ d⌋), the tail is small enough for any prefix that passes both signed integer checks. The exact scale can permit a shorter prefix, as it does for −643. The theorem proves weak BSD under the rank, sign, central cancellation and successful finite-check hypotheses stated in the file. [Uniform cutoff and weak BSD criterion](BSDFermatMomentCutoff.lean)

The twist by 109 has verified rank and order two, yet at precision 2²⁰ the running-sum check fails by coefficient 786 and stays failed for every longer prefix. This identifies a limit of the present sign condition. A prospective improvement is to bound the signed quadratic sum itself on each interval, allowing its derivative to change sign. [Rank-two control](BSDFermatSplineControl.lean)

### An unbounded family of Fermat quadratic twists

For every bound H there is a positive squarefree d > H with d ≡ 1 mod 12 for which
the rational points on y² = x³ + 16d³ have rank at least two.
`BSDFermatUnboundedTwists.of_prime` constructs such a d divisible by a prescribed
prime p > 2 satisfying p ≡ 1 mod 4368. Set s = 12p − 1 and
F = (s³ + 243p³)³ − 2·243³p⁹. The parameter d is the squarefree part of 2pF.
Explicit points on the twist and its three-isogenous companion give independent
descent contributions. The valuation of 2pF at p is one. Consequently the
parameters include infinitely many different positive squarefree integers. The
corresponding Hasse–Weil L-functions have entire continuations of finite even order.
For q dividing F away from 3p there are residues z and w with z³ = 2 and
w³ = 9(z − 1) mod q. At the base v = 1 the squarefree parameter 1935424705
has five prime factors admitting a cube root of two. The resulting upper
bound of ten leaves its exact rank open in the Lean certificate. PARI/GP
two-descent with both polynomial points gives lower and upper rank two, with
Cassels pairing rank two. Run `gp -q -f check-bsd-fermat-family.gp` to
reproduce the computation. This gives a target for a formal upper bound.

### A quadratic prefix certificate for the second derivative

`BSDFermatQuadraticCriterion.second_positive` bounds the second logarithmic moment
by checking the integrated quadratic profile on intervals between logarithms
of consecutive coefficient indices. For d ≥ 84 and N + 1 ≥ d(6 + ⌊log₂ d⌋)
the growth bound on Fourier coefficients alone absorbs both the omitted tail
and any negative terminal slopes. The interval inequalities still require
verification. `BSDFermatUnboundedTwists.weakBSD` combines the test with
explicit arithmetic hypotheses on the polynomial family. Unconditional weak BSD
for infinitely many members of this family remains open here.

At d = 109 the new test gives a second logarithmic moment greater than 41 even
though the earlier first-order check fails at the same cutoff of 1307 terms.
At d = 457 it gives a lower bound greater than 68 using 2100 terms. The exact
central cusp sum and rational three-descent then prove weak BSD at rank two
for y² = x³ + 1527103888 and its companion y² = x³ − 41231804976.
The numerical bounds refer to the second logarithmic moment in
`BSDFermatSecondOrderTest.second`.

### Two-descent on the polynomial twists

For the curve y² = x³ + 16d³, a finite list of primes and tables of integral
generators in ℚ(∛2) give an executable upper bound for the rational rank.
The list must contain each prime dividing the odd squarefree d at which two
has a cube root. For each global descent class the proof chooses generators
at those primes, determines its possible unit factors, and tests the same
class at each available residue root. Positive norm fixes the sign of the
unit factor. Two rational points represented by the same row give the same
class modulo doubling. Thus 2 to the power of the rational rank is bounded
by the number of passing rows. See [the rank theorem](BSDFermatSievedRank.lean)
and [the local residue tests](BSDFermatResidueSieve.lean).

At the polynomial parameter s = 5, v = 1, the squarefree twist parameter
is d = 10569109 = 31 · 340939. Four rows pass. Points on both three-isogenous
curves give the matching lower bound, so the rational rank is exactly two.
At s = 11, v = 1, the base of the earlier progression, d = 1935424705.
Sixteen rows pass, giving the rank interval [2, 4]. PARI/GP's independent
rank computation for the base gives [2, 2] using the Cassels pairing.
[Lean proofs for both curves](BSDFermatSieveExamples.lean).

The first curve also diagnoses a limitation of the present analytic criterion.
At interval 374977 the normalized quadratic spline recurrence has a negative
upper bound for every precision. With exact logarithmic knot widths the
adjusted profile itself is below −11 at log(2000001). The required cutoff
is N + 1 ≥ 306504161. The [reproducible integer calculation](check-bsd-fermat-spline.py)
uses directed rounding and the series for 2 atanh(1/(2n+1)). All two million
curve coefficients were independently cross-checked against PARI/GP's ellan.
This analytic diagnostic is separate from the Lean rank proofs. It suggests
estimating the signed contributions of intervals to the second derivative.
The order of vanishing for this twist remains to be certified.

### Signed estimates for the second derivative

The unadjusted quadratic profile can turn negative while its integral
against the exponential kernel stays positive. The new criterion bounds
the profile by zero on the initial intervals, by one on the middle
intervals, and by minus one on the remaining intervals. The two breakpoints
are A+1 and B+1 in the variable of integration. Integrating these bounds
gives an explicit difference of two exponentials. The last knot contributes
an additional error from its two derivatives. The omitted Fourier tail is
bounded geometrically. At the stated conductor cutoff this proves
k times the second logarithmic moment is at least 1/8, with
k = 2π/(√27 d). When the central symbol vanishes, the actual second
derivative of the entire Hasse–Weil continuation is twice this scaled
moment and is therefore at least 1/4. The proof also gives the leading
derivative at arbitrary finite order for a signed Mellin model.
[Derivative normalization](BSDSignedLeadingDerivative.lean) · [Signed integral](BSDSignedSplineMoment.lean) ·
[Uniform quantitative criterion](BSDFermatSignedCriterion.lean)

For y² = x³ + 16d³ at d = 229, Lean checks the entire weak BSD statement.
Independent three-isogeny descent witnesses and the two-descent upper bound
give rational rank two. The exact central symbol and a 2977-term signed
moment certificate give analytic rank two. [Lean proofs](BSDFermatSignedExamples.lean)

At d = 10569109 the previously checked rational rank is two. Lean proves
weak BSD from three explicit integer checks at N = 310000000. An external
C++ run verifies all three. The minimum signed profile numerators are 0,
1183253615353, and −354444970780 on the three ranges, with denominator
1099511627776. The weighted integral therefore retains a positive margin.
The normalized Horner sum lies in [−136637312, 136433312] divided by
4503599627370496. Its initial enclosure includes the entire infinite tail.
This interval lies inside the gap for the central modular symbol. An
independent integer computation of the two coordinates of the Eisenstein
symbol returns (0,0). The program additionally checks all Fourier coefficients
up to N using prime trace identities and the Euler recurrences.

The finite arithmetic at d = 10569109 is reproducible outside Lean. The
published Lean theorem for that twist has the three finite checks as
hypotheses. The theorem at 229 has no such hypotheses. To reproduce the
large calculation in roughly 1.25 GB of working memory, run

```sh
g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all check-bsd-fermat-signed.cpp -o /tmp/check-bsd-fermat-signed
/tmp/check-bsd-fermat-signed
```

[Integer verifier](check-bsd-fermat-signed.cpp) ·
[Central-value enclosure](BSDFermatCentralEnclosure.lean) ·
[Exact finite checks for both curves](BSDFermatSignedExamples.lean)

### Independent families with rank-zero weak BSD

For every positive modulus M and every bound H, there is an increasing
sequence of pairwise coprime positive integers such that every finite
subproduct d is squarefree and congruent to 1 modulo M. Different finite
subsets give different d. Every prime dividing any such d exceeds H and
has no cube root of 2. On both y² = x³ + 16d³ and its rational
three-isogenous partner y² = x³ − 432d³ the algebraic and analytic ranks
are zero. Taking products of the first n parameters gives 2ⁿ distinct
twists of each model. The proof also allows a prescribed lower bound on
the number of prime divisors.

The prime supply follows by factoring a primary Eisenstein integer
1 + 3Kω, where K is an odd multiple of every odd prime up to H.
Its norm is prime to those small primes. Each rational prime divisor
splits, and some primary prime factor has odd imaginary coordinate.
The trace formula gives an odd Frobenius trace at that prime, so the
cubic x³ = 2 has no solution there. Finite pigeonholing and Euler's
theorem supply disjoint squarefree products congruent to 1 modulo M.

The two-descent table also persists under these auxiliary twists. If
the product of its table primes divides d, a squarefree multiplier c
made of new cubic nonresidue primes, congruent to 1 modulo d, produces
exactly the same rows. For the rank-two parameter 10569109, arbitrarily
large squarefree twists 10569109c have rational rank at most two and c
can be prescribed to be 1 modulo M. Proving rational rank two and
analytic order two together on an unbounded subfamily remains open.

[Prime supply](BSDFermatNoncubeInfinitude.lean) ·
[Congruence and factor counts](BSDFermatCongruentProducts.lean) ·
[Independent rank-zero twists](BSDFermatIndependentTwists.lean) ·
[Two-descent stability](BSDFermatStableSieve.lean)

### Why the current upper and lower rank-two families cannot be combined

Let F(v) = ((12v−1)³ + 243v³)³ − 2·243³v⁹ and D(v) = 2vF(v).
If every prime of the normalized twist admitting a cube root of 2
divides B, the squarefree part e of F(v) divides 2B. For a prime p
dividing e with p different from 2, the polynomial gives p coprime to
3v, and the valuation identity from D(v) = m²d gives p dividing d.
The polynomial cofactor also supplies a cube root of 2 modulo p.

For B = 10569109 this leaves eight possible e. The two-point lower
bound uses v congruent to 1 modulo 7 and modulo 13. Then F(v) equals
1 modulo 7 and 12 modulo 13, and always equals 2 modulo 3. For every
one of the eight e, one of these residues rules out F(v) = e y².
Consequently the two-point progression and the four-row family have
empty intersection, even allowing arbitrary square factors in D(v).
This disjointness theorem is unconditional in Lean.

There is a further classical obstruction when v varies freely and B
is fixed. The Lean proof checks that F has degree nine and no repeated
complex root. Each candidate e gives a smooth projective hyperelliptic
curve of genus four with affine equation F(v) = e y². Faltings's
theorem gives only finitely many rational points on each. This use
of Faltings is an inference outside the Lean development. An infinite
rank-two argument using this pencil must allow the primes in the
descent table to vary or use different rational point witnesses.
[Polynomial and local obstruction](BSDFermatPolynomialSupport.lean) ·
[Faltings](https://doi.org/10.1007/BF01388432)

### Moving descent primes in a point-bearing Fermat pencil

Write C(s,v) = s³ − 9s²v + 81sv² − 243v³ and
S(s,v) = s⁶ + 9s⁵v + 243s³v³ + 4374s²v⁴ + 19683sv⁵ + 59049v⁶.
The degree-nine cofactor ((s³ + 243v³)³ − 2·243³v⁹) equals C(s,v)S(s,v).
When S(s,v) is a prime q away from 3v, three explicit integral elements
of ℤ[∛2] have norm q. Their vanishing at the three different cube roots of
2 modulo q gives a complete descent table that varies with s and v.

On the shifted pencil s = 12v − 7, let D(v) = 2v C(s,v) S(s,v). The two
polynomial points give rational rank at least two whenever v is positive
and congruent to 1 modulo 301. For each prime v > 7 congruent to 1
modulo 3612, the positive squarefree part d of D(v) is divisible by v and
is 1 modulo 12. This gives unbounded distinct twists. The row bound can
use the number of distinct ideal labels after the local tests. Different
unit choices with the same label yield the same ideal exponents modulo two.

Lean proves exact rational rank two on y² = x³ + 16d³ for both of the following
squarefree twists. The primes in each factorization have kernel-checked
primality certificates. In both examples D(v) = 4d.

| v | d |
|---|---:|
| 767551 | 270687952962296809365074266946994754135127292706605025203403839118609 |
| 1137781 | 13867051591216395151496870776424963215900202025270206166991468628323309 |

The second v is itself a prime congruent to 1 modulo 3612. At the first v
eight rows project to four ideal labels. At the second v four rows give four
labels. The analytic target in both cases is vanishing of the central
modular symbol score and nonvanishing of the second logarithmic moment.
Both analytic tests remain open on these examples.

The generators satisfy quadratic character identities across the pencil.
At the distinguished cubic root r with s = 3v(1−r+r²), the first two
sextic generators, multiplied by S, have the square class of r−1.
At the two other cube roots x they have the square class of 1−x.
The third generator, multiplied by S, is a square at every root. For
v = 1 and s congruent to 5 modulo 12, quadratic reciprocity gives
(3s/q) = −1 at the prime q = S(s,1). The distinguished unit r−1 at q
is then a nonsquare. Two explicit square identities rule out the first
two nontrivial pure sextic choices in the test at the third root when
the unit exponent is zero.

A separate PARI/GP survey checks prime values, generator norms, roots
and all local residue tests. Among the first 45 eligible parameters on
s = 12v − 7 with v congruent to 1 modulo 301, 42 have four surviving
labels and three have eight. In the first 180 eligible cases of
s = 12v − 1 with v congruent to 1 modulo 91, all have sixteen labels.
The script specifies the selection rules, including the primality of
C/2 and S and the cubic nonresidue condition on the squarefree part
of v. The survey establishes a finite comparison. Infinitude of eligible
prime pairs and exact rank two on an unbounded set remain open.

[Moving table](BSDFermatMovingTable.lean) ·
[Unbounded shifted pencil](BSDFermatShiftedPencil.lean) ·
[Exact rational ranks](BSDFermatMovingExamples.lean) ·
[Quadratic characters](BSDFermatMovingCharacters.lean) ·
[Reciprocity obstruction](BSDFermatMovingExclusion.lean) ·
[Reproduce the survey with PARI/GP](check-bsd-fermat-moving.gp)

### The generic rank, two jumps, and a central zero cluster

Both pencils are parametrizations of the twist of E₀: y² = x³ + 16 by
g(t) = 6((3t³+1)³−2). For s = 12v−a, put t = s/(9v). Then
2v((s³+243v³)³−2·243³v⁹) = (2187v⁵)² g(t), and v = a/(12−9t).
In particular D₇(7v) = 7¹⁰D₁(v). The two earlier integral progressions
sample different rational parameters of this same generic curve.

The generic Mordell–Weil rank is **2 over ℚ(t)** and **4 over ℚ̄(t)**.
Here is a classical argument using the kernel-checked polynomial identities
and small-field counts. The smooth double cover C: w²=g(t) has genus four
and rational infinity. It maps to E₀ by
(x,y) = (2(3t³−1)/(3t²), 2w/(9t³)), and to E₁: y²=x³−432 by
(x,y) = (6(3t³+1),6w). Both maps extend over C, send infinity to infinity
and have degree three, as follows from their x-coordinates. Their pullbacks
of dx/(2y), multiplied by 2w/dt, are 9t³+6 and 9t². They are linearly
independent, including after composing the second map with the three-isogeny
E₁ → E₀. Thus Jac(C) has E₀² as a rational isogeny factor.

At five, E₀ has trace zero. C has 6 and 42 points over the fields of 5
and 25 elements. The reciprocal quartic remaining after the two elliptic
factors is X⁴+aX³+bX²+5aX+25. The two counts force a=0 and b=−2.
The full Frobenius polynomial is (X²+5)²(X⁴−2X²+25). Independent enumeration
over degrees one to four gives [6,42,126,618]. No root β of the residual
quartic can become an elliptic eigenvalue after taking any positive power.
In fact β² and 2−β² have product 25. Their nth power sum is 2ⁿ modulo
five for n≥1, while equality with a corresponding power of a root of
X²+5 would make this sum 2(−5)ⁿ. Consequently the residual surface has
no E₀ factor even geometrically. Any such factor in characteristic zero
would specialize at a prime over five after a finite field-of-definition
extension, by good reduction and functoriality of the ℓ-adic Tate module
for ℓ≠5. The characteristic-zero multiplicity is therefore exactly two.
The rank follows from the twist correspondence with Hom(Jac(C),E₀)
and the respective endomorphism ranks one and two.
[Maps and differentials](BSDFermatGenericCover.lean) ·
[Point counts](BSDFermatCoverCounts.lean) ·
[Frobenius calculations](BSDFermatCoverFrobenius.lean) ·
[Rubin–Silverberg, Remark 2.12](https://arxiv.org/abs/math/0010056) ·
[Milne, Abelian Varieties](https://www.jmilne.org/math/CourseNotes/AV.pdf).

There is also an integral conclusion over ℚ(t). Write P for the first
map and Q for the second followed by the three-isogeny. Based maps have
the quadratic degree pairing from the symmetric divisor of the origin.
Rotation t ↦ ζ₃t leaves Q fixed and acts on P by complex multiplication
by ζ₃, so the two are orthogonal. In particular deg(aP+bQ)=3a²+9b².
Each is primitive on its own rational line. A nontrivial division of Q
could only be by three, which would produce a degree-one map from a
genus-four curve to an elliptic curve. The degree of P rules out any
division. For any based rational map R=aP+bQ with rational coefficients,
the sum over the three rotations is 3bQ, defined over ℚ. The complementary
sum 3R−3bQ is 3aP. Primitivity gives 3R=mP+nQ for integers m,n.
The degree formula modulo nine forces 3 to divide m, and primitivity of
Q then forces 3 to divide n. Every torsion section is constant on C and
anti-invariant, hence a rational 2-torsion point of E₀. There is no such
nonidentity point. P,Q therefore generate the rational generic group.
These Jacobian, degree and specialization arguments are outside Lean.

At the good reduction over 𝔽₅(t), the L-polynomial is
(1−25T²)⁴(1+10T²+625T⁴)². To see this, for every extension field
sum the Frobenius traces of the twists at t. The sum equals
a(E₀)·Σₜχ(g(t)) = −a(E₀)·Tr(Frob | H¹(C)), with the traces taken over
that extension. The ramified branch fibers, including infinity, have
zero local trace. Taking the exponential generating series with
coefficients divided by the extension degree gives det(1−T Frob | H¹(E₀)⊗H¹(C)).
Over 𝔽_{5ⁿ}(t) the central order is exactly four for odd n and eight for
even n. The elliptic eigenvalues are opposites whose squares equal −5.
The quartic contributes no central zero over any extension, by the
power-sum calculation above and stability of both factors under α ↦ 5/α.
The surface is dominated by E₀×C via the quadratic twist map, so
function-field BSD applies here. The central order of a rational specialization requires a separate comparison.
[Exact polynomial and central multiplicities](BSDFermatCoverFrobenius.lean) ·
[PARI/GP checks](check-bsd-fermat-pencil.gp) ·
[Ulmer, Elliptic curves over function fields, Lecture 3](https://arxiv.org/abs/1101.1939).

**An unbounded family with analytic order at least three.** Take primes
p≡1205 (mod 3612) on s=12p−7. This congruence preserves both
point-independence tests. The normalized positive squarefree twist d
satisfies d≡5 (mod 12), since D(p)≡20 (mod 48). The new prime p divides d
with multiplicity one, giving unbounded twists. Lean proves that the
rational rank is at least two and that the analytic order is finite and odd
on each such twist. The classical analytic-rank-one theorem of
Gross–Zagier and Kolyvagin excludes a simple zero because the rational
rank is at least two. Thus the analytic order is at least three on this
unbounded family over ℚ. In Lean the last deduction takes the rank-one
implication as an explicit hypothesis. Equality of the two ranks for this
family remains open here.
[Opposite-sign progression](BSDFermatOddPencil.lean) ·
[Wiles’s account of the rank-one theorem, pp. 3–4](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf).

**A rank-four specialization over ℚ.** At t=13/18 we have
g(t)=(109/34992)²·4740013, and 4740013=1423·3331 is positive, squarefree
and 1 modulo 12. Lean proves rational rank exactly four. Sixteen rational
points are distinguished modulo doubling by pairwise halving-quartic
obstructions at 5, 11, 17 and 23. The two split primes give the matching
upper bound. At t=−3/4, the squarefree twist is −3175206. The same Lean
method proves rank at least five with 32 distinct classes. An independent
PARI two-descent gives the interval [5,5] and five independent points.
These parameters belong to the common rational pencil. Neither is in
the earlier prime-parameter progression.
[Generic halving certificate](BSDFermatSeparatedCoordinates.lean) ·
[Rank four](BSDFermatRankJump.lean) · [Rank at least five](BSDFermatRankFiveJump.lean).

For d=4740013 put k=2π/(√27 d) and Mⱼ=∫₁^∞ θ(t)log(t)ʲ dt with the
actual twisted Fourier coefficients. An external directed computation
gives |kM₀|<4.3·10⁻¹³, |kM₂|<2.0·10⁻¹¹ and 11694<kM₄<11695.
Since L(1)=2kM₀, the integer central score and its period gap prove
L(1)=0 exactly. The sign is even and the fourth completed derivative
is nonzero. Hence the analytic order is **two or four**. Weak BSD for
this rational curve is equivalent to the exact equality M₂=0.
The enclosure of M₂ contains zero.

The checker uses the real-line trapezoidal rule on the even analytic
function k exp(z)θ(exp(z))zʲ. The line integral of its absolute value
on either strip boundary |Im z|=1 is bounded by
(24/k)∫₀^∞ e⁻ˣ(x+1)ʲ dx. The mesh is 1/8, Fourier polynomials are bounded
by signed integer Horner arithmetic, and the program includes both
Fourier and grid tails. On either circle of radius 2·10⁻⁷ or 1/200 around
s=1, the quartic Taylor term of kΛ(s)/2 strictly dominates the remaining
terms. Indeed each Taylor coefficient is at most 3/k in absolute value,
and the constant term vanishes exactly. Rouché gives four zeros counting
multiplicity inside the smaller disk and none in the intervening annulus.
Lean proves the rank and the general fourth-order criterion. The numerical
enclosures and deductions using them are external to the Lean kernel.
[Lean fourth-order criterion](BSDFermatFourthOrderTest.lean) ·
[Reproduce the enclosures](check-bsd-fermat-jump.py) ·
[Integer evaluator](check-bsd-fermat-jump.cpp) ·
[Trefethen–Weideman, Theorem 5.1](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf).

### A rank-three specialization and two cyclotomic towers at rank four

**The specialization at t = −1/3.** The covering polynomial has value
(2/27)²(−1419). The twist with parameter −1419 is three-isogenous to the
twist with parameter 473. On the latter, y² = x³ + 16·473³, three rational
points have coordinates (−7568/9, 894916/27), (−688, 36980), and
(−88, 41140). Eight classes modulo doubling, distinguished using reductions
at 5, 17, and 31, give the lower bound three. The matching two-descent
upper bound gives rational rank exactly three. [Lean rank proof](BSDFermat473Rank.lean).

The sign is negative. Write k = 2π/(473√27) and q = exp(−k).
A rational enclosure using 64 blocks of 32 Fourier coefficients bounds
the sum of the negative terms in the cubic Mellin estimate by
22,885,517/100,000,000. The positive first term exceeds 23/100, using
1/392 ≤ k ≤ 1/389. This proves strict positivity of the cubic logarithmic
moment. Lean proves that every continuation has order one or three.
The classical analytic-rank-one theorem would force rational rank one
in the first case. Consequently both three-isogenous curves satisfy weak
BSD with rank three. The restriction of the classical theorem to the
single curve with parameter 473 is an explicit hypothesis of the Lean
conclusion. The higher-rank branch is unconditional in Lean.
[Signed coefficient bound](BSDFermat473Tail.lean) ·
[General cubic test](BSDFermatCubicCriterion.lean) ·
[Two curves](BSDFermat473BSD.lean) ·
[Wiles on the rank-one theorem, pp. 3–4](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf).

**Two p-adic orders for the rational rank-four curve.** Keep d = 4740013
and E given by y² = x³ + 16d³. At p = 7, 13 the Frobenius traces are
1 and −5 respectively. Both primes are good ordinary. Let F(T) be the
ordinary cyclotomic p-adic L-series on the trivial tame component,
using 1+p as generator. The following normalization defines an integral
measure and changes the usual L-series by a nonzero scalar.

Let V(r) be the conductor-27 complex cusp value divided by its nonzero
value at zero. For a rational cusp r set
S(r) = Σ χ_d(k) Re V(r+k/d), summing over k modulo d. The additive
Gauss-sum identity gives the plus modular symbol of the twist up to a
single nonzero scalar. It follows first in the upper half-plane by
expanding the primitive into its Fourier series, then at the cusp by
taking the vertical limit. All 2 Re V(r) are integers, so S(r) is
p-integral at both odd primes. The ordinary root α is a unit. The measure
of a+pⁿℤ_p on the units is
α⁻ⁿ S(a/pⁿ) − α⁻ⁿ⁻¹ S(a/pⁿ⁻¹). [Ordinary measure formula, §3](https://wstein.org/papers/mcom2649-iwasawa-alg.pdf).

Project to the first cyclotomic layer, of order p. Bin a modulo p² by
the unique j modulo p for which a/(1+p)ʲ is a Teichmüller unit. Each bin
contains one lift of each nonzero residue modulo p. The common contribution
Σ S(b/p) is exactly zero at both primes. Write B_j for the sums
of S(a/p²) in these bins. Up to the unit α⁻² the projected measure is
Σ B_j (1+T)ʲ. In the residue field the projection ideal is (Tᵖ).
Thus all coefficients through degree four are those of this polynomial
up to the same unit.

| p | Σ S(b/p) | Coefficients of degrees 0 through 4, before the unit α⁻² |
|---|---:|---|
| 7 | 0 | 0, 0, 0, 0, 5 modulo 7 |
| 13 | 0 | 0, 0, 0, 0, 7 modulo 13 |

Both algorithms sum the complete first layer. The first uses the
conductor-27 translation and inversion formulas and groups directly by
a common numerator. The second uses ordinary continued fractions,
the 36 Manin symbols of Γ₀(27), and separate loops over a and the twist
character. PARI independently regenerates the Manin symbols and evaluates
two smaller complete controls. Lean verifies the binomial transforms of the
two resulting integer vectors and the general coefficient-lifting and
unit-factor arguments. Identifying these vectors with the modular-symbol
sums and applying the following published theorems are external to Lean.
[Two evaluators](check-bsd-fermat-cyclotomic.cpp) ·
[Lean layer calculations](BSDFermatCyclotomicLayers.lean).

Kato’s Theorem 18.4 bounds the corank of the p-primary Selmer group by
the ordinary p-adic order for good reduction. The rational rank gives a
lower bound four on this corank by Kummer theory. The unit fourth
coefficient gives an upper bound four on the order. Thus both coranks
and both p-adic orders equal four, and the 7-primary and 13-primary parts
of the Tate–Shafarevich group over ℚ are finite.

In this integral normalization F(T) = T⁴ U(T) with U a unit. For every
nontrivial finite-order character of either cyclotomic ℤ_p-extension,
the evaluation point ζ−1 is nonzero with |ζ−1|_p < 1. The series is
nonzero there. Ordinary interpolation therefore gives a nonzero complex
central value for every such character twist. Kato’s Corollary 14.3(2)
makes each corresponding nontrivial character component of the points
finite. Tensoring with ℚ and decomposing the finite abelian Galois
action shows that E has rational-point rank four over every finite layer
of each tower. Artin factorization leaves the complex central order over
every such layer equal to the unresolved rational central order, two or
four. [Kato, Corollary 14.3 and Theorem 18.4](https://www.numdam.org/item/AST_2004__295__117_0/).

As an independent arithmetic check, reductions at 41, 79, 83, 163
give a matrix of determinant 1 modulo 7 on the four exhibited points.
Reductions at 43, 97, 103, 139 give determinant 12 modulo 13. Each row
projects to the subgroup of order p by multiplication by #E(𝔽_ℓ)/p.
The four points generate a subgroup of index prime to both 7 and 13 in
the free rational group. The ordinary cyclotomic height determinants
on these four points are 5·7² modulo 7³ and 5·13⁴ modulo 13⁵.
The calculation checks both a directly computed regulator and the
determinant of the ordinary height matrix. [Saturation and height checks](check-bsd-fermat-heights.gp) ·
[PARI normalization](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ellpadicregulator).

For reproduction, run the following from this directory.

```sh
g++ -O3 -std=c++17 -fopenmp check-bsd-fermat-cyclotomic.cpp -o /tmp/bsd-fermat-cyclotomic
OMP_NUM_THREADS=4 /tmp/bsd-fermat-cyclotomic
gp -q check-bsd-fermat-heights.gp
```

**What the complex rank-four case still needs.** The outstanding equality
is M₂ = 0. For comparison, E has complex multiplication by ℚ(√−3),
and 13 splits there. For every admissible auxiliary triple in Castella’s
Theorem B, its generalized Kato class at 13 must vanish. A nonzero
class would force Selmer dimension two, contradicting the rational rank
four. To use this route to settle the complex order, one would still
need to prove that complex order two forces a nonzero class for some
admissible triple on E. The exact p-adic computations above settle the
cyclotomic orders without supplying that implication. [Castella, Theorem B](https://arxiv.org/abs/2204.09608).

### A full rational basis and a fourth-derivative comparison

Take d = 4740013 = 1423·3331 and E given by y² = x³ + 16d³. The four
points of the [rank computation](BSDFermatRankJump.lean) generate E(ℚ).
Their full regulator, with the x-height normalization of formal-conjectures,
is 25020.08867190927969 with absolute error below 3.2·10⁻¹⁵.
Both the 2-primary and 3-primary parts of the Tate–Shafarevich group vanish.

**Bounding the index.** Write u = x/(4d) = A/B in lowest terms with B > 0.
The x-coordinate after doubling, in the same scale, is F/G with
F = A(A³−2B³) and G = B(4A³+B³). Two polynomial identities show that
gcd(F,G) divides both 9A⁷ and 9B⁷. Reduction modulo 9 rules out
divisibility by 9. With H = max(|A|,B), the real maximum of |F| and |G|
is between H⁴/2 and 5H⁴. The difference between the new logarithmic height and four times the
old logarithmic height is therefore at most log 6 in absolute value.
After n steps the normalized height differs from its limit by at most
log(6)/(3·4ⁿ). Replacing u by x changes their naive heights by at most a
fixed constant and preserves the limit. [Duplication and tail bounds](BSDFermatDuplicationHeight.lean).

For each finite rational point, w = yB²/(4d) satisfies w² = dG.
Squarefreeness implies d divides the nonzero integer G, so d ≤ 5H⁴. Lean proves
the lower bound for the canonical height of every finite rational point, using the actual point group duplication law and the upstream height.
Here it exceeds 2.843. [Rational point theorem](BSDFermatPointHeight.lean).
Good reduction at 5 and 7 gives group orders 6
and 7 respectively. PARI independently verifies trivial rational torsion.

In dimension four, open balls of radius half the square root of the
height lower bound have disjoint interiors on the full Mordell–Weil
lattice. Their volume gives a lower bound π² h_min²/32 for its
covolume. Dividing the covolume of the four points by this bound gives
index below 63.44. For each of the 18 primes below 64, four explicit
good reductions and discrete logarithms give an invertible matrix over
the residue field. These maps rule out every prime divisor of the
index. Lean proves the abstract cokernel argument. The witness matrices,
point arithmetic, ball volumes and numerical determinants are evaluated
outside Lean. [Saturation theorem](BSDFermatLatticeSaturation.lean) ·
[Local calculations](check-bsd-fermat-heights.gp).

**Two and three descent.** PARI gives [4,4,0] in the first three
positions of ellrank, with trivial rational torsion. The 2-Selmer
dimension is four by the documented relation between these entries.
The cubic descent field is ℚ(∛2), and its number field data pass
bnfcertify. The rank-four Kummer image exhausts the 2-Selmer group, so
Sha[2] is zero. Hence Sha[2ⁿ] is zero for every n. [PARI ellrank](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ellrank).

For any squarefree d > 1 congruent to 1 modulo 12, let K = ℚ(√−3d)
and let φ be the canonical three-isogeny from E to its companion E′
with coefficient −432d³. The φ-Selmer group embeds in Cl(K)[3].
Indeed its representatives in K×/K×³ have cube norm. At all primes
away from 3d, including 2, good reduction on the target puts the local
class in the unit subgroup. Each prime dividing 3d ramifies with
residue degree one in K, so cube norm again forces the ideal valuation
to be divisible by three. Taking the cube root of the resulting
principal ideal gives a class in Cl(K)[3]. The kernel is trivial since
the only units of K are ±1, both cubes.

Both rational isogeny kernels are trivial. For k = 16d³, the local
Selmer ratios for φ at infinity and at 3 are 1/3 and 3, respectively.
At every other prime the ratio is one, since v₂(4k) = 6 and the other
valuations away from 3 are zero or three. Cassels' formula therefore
equates the two isogeny-Selmer sizes. The exact sequence for
multiplication by three bounds the full 3-Selmer dimension by twice
the 3-rank of Cl(K). In particular, the earlier unbounded positive
rank-at-least-two pencil gives unbounded d with 3 dividing the class
number of ℚ(√−3d). [Bhargava, Elkies and Shnidman, Remarks 19–20, Propositions 28–29 and §7.3](https://arxiv.org/abs/1610.05759) ·
[Unbounded rational ranks of at least two](BSDFermatShiftedPencil.lean).

At d = 4740013 the class group has invariant factors 144 and 18.
PARI certifies the class group, and enumerating all 2592 reduced
primitive forms independently gives nine classes killed by three.
The upper bound on Sel₃ is thus four, attained by the rational points.
It follows that Sha[3ⁿ] is zero for every n. Consequently at both p = 2
and p = 3 the pⁿ-Selmer group has order p^(4n) for every n. For the four earlier rank-two curves d = 85, 109, 229, 457, each imaginary
quadratic class group has 3-rank one and each computed two-descent gives
[2,2,0] with trivial rational torsion. The same argument makes both
primary parts zero on all four curves. At the base d = 1935424705 of the
earlier unbounded family the behavior at 2 differs. Its [2,2,2] descent
with trivial rational torsion gives dimension two for Sha[2] and for
Sha[2]/2Sha[4]. Hence Sha[4] = Sha[2], and its entire 2-primary part is
(ℤ/2ℤ)². [Base two-descent](check-bsd-fermat-family.gp). The descent
comparison is classical and external to Lean.

**The complex coefficients.** Let k = 2π/(√27 d) and use the previous
normalized half-Mellin moments. Since L(1) = 0 and the completed
function is even about 1, L″(1)/2 = kM₂. Expanding kˢ/Γ(s) at 1 gives

    L⁽⁴⁾(1)/4! = kM₄/12 + kM₂·((log k + γ)² − π²/6)/2.

The minimal model has coefficients [0,0,1,0,(d³−1)/4] and discriminant
−27d⁶. Its real period is 2 B(1/3,1/2)/(4^(1/3)√d), from integrating
the minimal differential on its connected real locus. Its Tamagawa
product is 16. Using the full regulator and outward-rounded arithmetic
gives the unconditional enclosure

    0.99999999999 < L⁽⁴⁾(1)/(4! · Ω · 16 · Reg) < 1.00000000001.

Under full BSD the only possible positive integer order of Sha is one.
The enclosure alone gives neither exact equality nor exact vanishing
of L″(1). The two possible complex central orders remain two and four.

There is also a quantitative test on a proposed formula for the second
derivative. The minimum Gram determinant R(P,Q) for two independent
rational points is 121.772482240297602 with error below 2.1·10⁻¹⁶,
attained by the first two basis points. To see this, take the exterior
square of the four-by-four height matrix. All leading principal minors
after subtracting 65 times the identity are strictly positive, so any
integer exterior coordinate vector of squared norm at least two gives
determinant greater than 130. Testing the six coordinate axes gives
the claimed minimum. Since |kM₂| < 2·10⁻¹¹, an identity
m L″(1)/(2Ω) = a R(P,Q) is impossible for independent P,Q, a nonzero
integer a, and an integer 1 ≤ m ≤ 14,000,000,000. This excludes a
specified class of comparisons. A theorem placing a nonzero derivative
in such a class is still needed for this strategy.

Run these commands in order. The first checks both Mellin input
intervals used by the last. The local and real calculations together certify the
full regulator. The Python files use python-flint.

```sh
python check-bsd-fermat-jump.py
gp -q check-bsd-fermat-heights.gp
gp -q -f check-bsd-fermat-family.gp
python check-bsd-fermat-regulator.py
```

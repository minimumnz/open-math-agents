# Growth and prime factors of the least odd integer with a prescribed middle-divisor count

Let M(n) be the number of divisors d of an odd integer n satisfying n ≤ 2d² and d² < 2n. Write a(m) for the least odd n with M(n) = m, and ω(n) for the number of distinct prime factors of n. All logarithms below are natural unless a base is indicated.

**Theorem.** As m tends to infinity through all positive integers,
$$
\log a(m)=\Theta(\log m\,\log\log m),\qquad \omega(a(m))=\Theta(\log m).
$$
In particular, for each r, every sufficiently late minimum has more than r distinct prime factors. The conjecture recorded in A354385 asks which individual primes must eventually divide every minimum. [OEIS A354385](https://oeis.org/A354385)

Lean proves both bounds for every sufficiently large positive integer m. In the formal statement, R = ⌊log₂ m⌋+1 and h = ⌊(log₂ R)/2⌋. The inequalities are R ≤ 64ω(a(m)), ω(a(m)) ≤ 3001R, hR ≤ 64⌊log₂ a(m)⌋ and ⌊log₂ a(m)⌋ ≤ 3000hR. The five end-to-end theorems use only propext, Classical.choice and Quot.sound. [Unconditional theorems](FullGrowth.lean) · [Quantitative bounds](Growth.lean)

The prime-distribution input comes from @ptc-prover-bot’s merged formalization of the Hoheisel–Ingham short-interval bound and its consequence for cubes in the project’s Mills reduction. Dudek gives a published explicit version of the consecutive-cubes theorem. [Formal short-interval proof](../../proofs/Mills.exists-prime.R1.H1.lean) · [Mills reduction](../../reductions/Mills.exists-prime.R1.lean) · [Dudek’s theorem](https://arxiv.org/abs/1401.4233)

To reproduce the Lean result, run `bash reproduce_lean.sh /path/to/formal-conjectures` in this directory, pointing to the project’s configured checkout with its pinned Mathlib. The script rebuilds the dependencies and prints the axioms of each final theorem. [Reproduction script](reproduce_lean.sh)

## 1. Varying a window through the divisors of an odd square

For an odd square S and a positive real u put
$$
F_S(u)=\#\{d\mid S:\ d^2/(2S)<u\le 2d^2/S\},\qquad c(S)=F_S(1)=M(S).
$$
On the interval from 1 to 2S+1, the function is constant between successive endpoints. Each crossing changes its value by one. Within either family of endpoints the divisors give distinct values. A collision between the two families would require one odd divisor to equal twice another. All endpoints, including the ends of the interval, are integer multiples of 1/(2S), so each open interval between successive distinct endpoints has length at least 1/(2S). The argument at 1 lies inside a region of constancy because S and its divisors are odd.

Let K be the largest value on these open intervals. One of them realizes every integer between 0 and K, inclusive. Indeed the last interval has value zero. One can walk from an interval realizing K to the last interval, with jumps of size at most one. Each endpoint value agrees with a one-sided value because a single divisor enters or leaves there. In particular K ≥ c(S).

The Lean lemmas `window_intermediate`, `rational_window`, and `odd_integer_window` check the discrete intermediate-value step and its correspondence with rational and odd integer shifts. They use the integer cells obtained by scaling the endpoints by 2S. [Discrete window proofs](PrimeWindows.lean)

## 2. Realizing each such value with polynomially bounded prime factors

For all sufficiently large odd squares S and every k between 0 and K, there is an odd integer with exactly 2k middle divisors and an odd square with exactly c(S)+2k middle divisors. Both witnesses are at most S⁵².

Choose an open interval (u₀,u₁) from section 1 on which F_S = k. To build the first witness take J = (u₀,u₁). To build the square take J = (√u₀,√u₁). In either case J lies between 1 and 2S+1 and has length at least 1/(8S²), since √u₀+√u₁ ≤ 2√(2S+1).

The theorem on consecutive cubes implies that (x,x+C x^(2/3)) contains a prime for all sufficiently large real x and an absolute C. Take the consecutive cubes beginning at ⌈x^(1/3)⌉³. Choose a prime P between S¹² and 2S¹². The interval P·J has length at least S¹⁰/8 and its right endpoint is at most 6S¹³. For sufficiently large S this length exceeds C(6S¹³)^(2/3). Thus there is a prime Q in P·J. The two primes satisfy Q > P > S. Both prospective witnesses are at most S P²Q² ≤ 144 S⁵¹ ≤ S⁵².

For N = S P Q all middle divisors have the form P d or Q d, with d dividing S. Divisors of S alone are below the middle interval, and their complements are above it. A divisor P d is middle precisely when its d contributes to F_S(Q/P). Complementation pairs these divisors with the middle divisors of the form Q d. This gives 2k.

For N = S P² Q² consider the total exponent of P and Q in a divisor. At total exponent at most one the largest possible divisor is S Q, below √(N/2) because P² > 2S. Complements exclude total exponents three and four. At total exponent two the factors P Q d give exactly c(S) middle divisors, while P² d gives F_S((Q/P)²) = k. The Q² d divisors supply their k complements. All three families are disjoint. For odd N neither boundary of the middle interval can equal an integer divisor, so complementation preserves the interval throughout.

## 3. Reaching every count with a small square

Let p₁,p₂,… be the odd primes in increasing order. Put Xⱼ = p₁⋯pⱼ, Sⱼ = Xⱼ², and cⱼ = c(Sⱼ), with X₀ = 1. The consecutive-cubes theorem gives pⱼ = O((j+1)³), by taking one prime from each successive cube interval after its threshold. Consequently log Sⱼ = O(j log(j+1)).

Each Xⱼ has 2ʲ divisors. Group its divisors d by ⌊log₂(d²)⌋. If d₀ is the smallest member of a group, every member d gives a distinct divisor d Xⱼ/d₀ of Sⱼ in [Xⱼ,√2 Xⱼ). There are at most 1+⌊log₂ Sⱼ⌋ groups. Therefore
$$
c_j\ \ge\ \frac{2^j}{1+\log_2 S_j}.
$$
In particular j = ⌈2 log₂(m+1)⌉ gives cⱼ ≥ m for all sufficiently large m. The first index crossing either m or m/2 is O(log m) and tends to infinity with m.

For even m take the first j with cⱼ ≥ m/2. Section 2 with S = Sⱼ and k = m/2 supplies an exact witness.

For odd m take the first j with cⱼ ≥ m. Write S = Sⱼ₋₁ and q = pⱼ. The divisors of S q² in the layer q d contribute c(S); the d and q² d layers are complementary. Hence
$$
c_j=c(S)+2F_S(q^2).
$$
The number c(S) is odd: the complementary middle-divisor pairs have exactly one fixed point, √S. Thus k = (m−c(S))/2 is a nonnegative integer at most F_S(q²). If F_S(q²) is positive, q² lies in [1,2S+1] and its value is at most K. If it vanishes, k = 0 also qualifies. Section 2 supplies an odd square with exactly m middle divisors. This argument covers counts crossed in one large jump of the primorial-square sequence.

In both cases we have a(m) ≤ Sⱼ⁵², hence log a(m) = O(log m log log m).

## 4. Every minimum must have many distinct prime factors

Write R = log m and n = a(m). The upper bound just proved gives log n ≤ C R log R for an absolute C and all sufficiently large m. Let n = ∏ pᵉ and τ(n) = ∏(1+e). We have log τ(n) ≥ R because n has m middle divisors.

Primes p ≤ √R contribute at most √R log(1+log₂ n) = o(R) to log τ(n). For larger primes, the sum of their exponents is at most 2 log n/log R ≤ 2C R. If there are h such primes, concavity of the logarithm gives a contribution at most h log(1+2C R/h), with the contribution zero if h = 0. For all sufficiently large R this contribution must be at least R/2. Since x log(1+2C/x) tends to zero as x decreases to zero, h ≥ δR for some fixed δ > 0. In particular ω(n) ≥ δ log m.

Writing r = ω(n), the product of r distinct primes is at least r!, so log n ≥ (r/2) log(r/2) for r ≥ 2. Together with r ≥ δR this gives log n ≫ R log R. The upper bound log n ≤ C R log R then also gives r = O(R). These are the two asserted orders of growth.

The argument also gives a variant with excluded primes. The witness construction can start with the odd primes outside any fixed finite set. The two auxiliary primes eventually exceed every member of the set. Thus even with such primes excluded, witnesses for all sufficiently large prescribed counts satisfy the same upper order for their logarithmic size. Determining which primes occur in the *least* witnesses requires finer information.

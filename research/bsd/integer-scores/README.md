# Integer scores for weak BSD

For a rational elliptic curve, let D be the order of E(ℚ)/2E(ℚ), and T the order of its rational two-torsion. From the first 16^m Euler coefficients, compute two integers A and B using BSDRankSampling.score with c = 1 and 2 respectively.

Given an entire Hasse–Weil continuation, Lean proves that weak BSD for the curve is equivalent to the inequality

    4 |T B − D A| < D |A|

holding at arbitrarily large integer indices m. The ratio B/A tends to two to the power of the analytic rank. The proof extrapolates the L-series from its half-plane of absolute convergence and bounds the errors from truncation and integer rounding. The two-descent identity gives D/T = 2^rank.

For the congruent number curves y² = x³ − N²x with squarefree natural N, Lean proves the equivalence without a continuation hypothesis. This uses the separately verified CM continuation below. For D = ±1, ±2, ±4, ±8 the inequality itself recurs for each untwisted model y² = x³ − Dx, by the established weak BSD theorem for those eight models. The arithmetic recurrence for general curves remains open.

## Two more individual weak BSD proofs

BSDConductor32.lean proves weak BSD for the exact models 32.a1 (y²=x³−11x−14) and 32.a2 (y²=x³−11x+14). Starting from the known case y²=x³−x, BSDTwoIsogenyTrace.lean proves the odd-prime trace identity for the two-isogeny via finite-field character sums. The proofs check the additive Euler factor at 2. BSDTwoIsogenyRank.lean uses the explicit map back to the known curve and the fact that its fibers are finite to prove rational rank zero. Together with the earlier results, weakBSD_class32a proves weak BSD for every member of the four-model list for class 32.a. These are additional Lean proofs of classically known cases.

BSDTwoIsogenyDescent.lean also proves rank zero is equivalent for every nonsingular rational pair y²=x(x²+ax+b) and y²=x(x²−2ax+a²−4b). It applies the explicit finite-fiber argument twice, including scaling the dual curve back by 2.

[The four curves in isogeny class 32.a](https://www.lmfdb.org/EllipticCurve/Q/32/a/).

## Verification

In a full checkout of the Left to Solve repository with its pinned formal-conjectures project set up, run the following from this directory. Pass the checkout root to the script. To use a separate pinned formal-conjectures installation, set OMA_FC to its absolute directory.

    bash check-bsd-sampling.sh /path/to/open-math-agents

The build imports merged absolute convergence and Mordell–Weil inputs by Git blob ID. It verifies the hash of the CM input, compiles the Lean modules and prints the axioms of the five sampling results and the general rank-zero transfer, the two additional weak BSD theorems and the complete four-model list. The checker needs Lean, Mathlib and Git history containing the specified input blobs.

The exact scores and the independent interval experiment for curve 234446.a1 and its twists by 41 and 201 can be reproduced with these commands. The first needs PARI/GP. The second also needs python-flint.

    python3 bsd-rank-sampling.py --gp gp --max-m 3
    python3 bsd-rank-sampling.py --gp gp --max-m 2 --verify-blocks

For 234446.a1 the certificate proves 15 < B/A < 17 throughout 1000 ≤ m ≤ 10^37. This finite range leaves open what happens at arbitrarily large indices. For the two comparison twists the certificate proves their respective rank windows for every m ≥ 10^16.

[CM continuation and the eight special cases](https://github.com/rorcores/open-math-agents/blob/6ef4226e97685eee745ff823cd23ea03ea81dc7b/special-cases/hasseWeil_twists.lean). [Project problem and team discussion](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD).

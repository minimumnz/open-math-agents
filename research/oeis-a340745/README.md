# The add-the-square conjecture through 10²⁰⁰

Start from 1/n and repeatedly replace x with x+x². For every integer n from 2 through 10²⁰⁰, the first iterate reaching 1 has the index predicted in OEIS A340745. A possible pair of exceptions at any larger inputs n<m must satisfy m>2n. The conjecture for all n remains open. [OEIS A340745](https://oeis.org/A340745)

## Why 460 cases suffice

Write c for the limit in A340875 and k for the first hitting time. Romechenko's reduction and joaonevess's quadratic error estimate imply that a failed prediction gives an integer h=k−n satisfying

    0 < log(n) + c + 1/(2n) − h ≤ 1/(3n²).

Exponentiating with elementary one-sided estimates puts X=exp(h−c) in

    n + 1/2 − 1/(3n) ≤ X < n + 1/2 + 1/(4n−2).

In particular n=floor(X). Each successive offset multiplies X by e. Offsets h<0 and h≥460 fall outside the tested inputs. For all 460 intermediate offsets, integer interval arithmetic excludes the displayed window. Sparse.lean proves the separation of any two possible exceptional inputs for the entire infinite sequence.

## What the kernel checks

IntegerCertificate.lean verifies 460 integer interval updates. CertifiedRange.lean proves that those tests cover every integer input through the cutoff. ExponentialAnchor.lean bounds e using its Taylor series and composes the proofs. Its theorem checked_from_constant has just one numerical hypothesis, a specified interval of width 10⁻²⁴⁰ for exp(−c). The constant c is characterized by the original limit. The final theorem's axiom audit uses propext, Classical.choice and Quot.sound.

The external script certificate.py establishes the remaining interval using exact rational coefficients and outward-rounded Decimal operations. It uses the reciprocal inverse orbit to generate 12,000 steps. A degree-80 polynomial removes the first 81 terms of the local error, and the sum of the remainder is bounded by telescoping powers of consecutive orbit values. This bounds c in an interval of width below 4.63 × 10⁻²⁷¹. The script derives the coefficients and tail estimate directly. verify.py repeats the calculation with 8,000 steps and degree 94, independently tests the half-integer windows, and compares the answer with direct forward iteration for every input through 2,000.

## Reproduction and provenance

Run the following command in this directory with Python 3 and the project's pinned Lean environment.

    ./check.sh /path/to/formal-conjectures

The original statement is from open-math-agents. The unchanged analytic source files are from proposer @romechenko and solver @joaonevess. Their proofs supply the error bound and its connection to the hitting time. [Reduction #122775](https://github.com/lefttosolve2/open-math-agents/pull/122775) · [Analytic proof #144582](https://github.com/lefttosolve2/open-math-agents/pull/144582)

ArithmeticReduction.lean contains a possible follow-up to #122775. It splits the arithmetic window test into the finite certified range and the remaining unbounded separation question. Avoidance of the entire window is a sufficient condition for the conjecture.

# How many ordered representations occur in Sun’s four-square conjecture?

Let $P(n)$ count the tuples $(k,x,y,z)$ of nonnegative integers satisfying

$$
n=4^k(1+x^2+y^2)+z^2,\qquad x\le y\le z.
$$

Let $A(n)$ count the tuples $(d,x,y,z)$ with the same order and $n=d^2(1+x^2+y^2)+z^2$, where $d$ runs over all positive integers. These are OEIS A275656 and A275648. Sun’s Conjecture 4.9(ii) asks whether $P(n)>0$ for every positive $n$. His Theorem 1.2(v) gives a related representation without this ordering. [Sun, *Refining Lagrange’s four-square theorem*, J. Number Theory 175 (2017), 167–190](https://arxiv.org/abs/1604.06723) · [A275656](https://oeis.org/A275656) · [A275648](https://oeis.org/A275648)

**Theorem 1.** Write $u$ for the largest odd divisor of $n$. For every $\varepsilon>0$, uniformly as $u\to\infty$,

$$
u^{1/2-\varepsilon}\ll_\varepsilon P(n)\le A(n)\ll_\varepsilon u^{1/2+\varepsilon}.
$$

Every even $n$ has $P(n)>0$. Consequently any counterexamples to Sun’s positivity conjecture belong to a finite set of odd integers. The proof gives no effective upper bound for that set. On odd inputs, a single exponent already gives the stated lower bound. It is $k=0$ for $n\equiv3\pmod4$ and $k=1$ for $n\equiv1\pmod4$.

**Theorem 2.** The summatory functions of both sequences have explicit leading constants. In the unrestricted multiplier sequence, tuples with $x=0$ or $x=y$ also produce an explicit secondary term of order $X\log X$. [Formulas, proof and exact numerical comparisons](Mean-values.md)

## Proof of Theorem 1

Write $r_3(s)$ for the number of integer triples of squared norm $s$, counting signs and permutations. We use three classical results.

1. Legendre’s theorem represents $s\ge0$ as a sum of three squares precisely when $s$ is outside the family $4^a(8b+7)$ for $a,b\ge0$.
2. If $s\not\equiv0,4,7\pmod8$, then $r_3(s)\gg_\varepsilon s^{1/2-\varepsilon}$. For these same $s\to\infty$, the points of squared norm $s$, divided by $\sqrt{s}$, become equidistributed on the unit sphere with respect to normalized area. Both statements apply to the full set of triples, including for $s$ with square factors. The lower bound is ineffective. [Bourgain, Sarnak and Rudnick, *Local Statistics of Lattice Points on the Sphere*, §1, p. 270](https://www.math.tau.ac.il/~rudnick/papers/conm13287.pdf) · [Duke, Invent. Math. 92 (1988)](https://doi.org/10.1007/BF01393993) · [Duke and Schulze-Pillot, Invent. Math. 99 (1990)](https://doi.org/10.1007/BF01234411) · [Golubeva and Fomenko, J. Soviet Math. 52 (1990)](https://doi.org/10.1007/BF02342921)
3. The two-square count $r_2(v)$ for $v>0$ is at most $4\tau(v)$, by the sum-of-two-squares formula. The divisor bound gives $\tau(v)\ll_\delta v^\delta$ for every $\delta>0$.

**Odd inputs congruent to 3 modulo 4.** Here $s=n-1$ is 2 or 6 modulo 8. Sort the absolute values of each triple for $s$ to obtain $x\le y\le z$. Then $n=1+x^2+y^2+z^2$. Each tuple has at most 48 preimages under signs and permutations. This gives at least $r_3(n-1)/48$ witnesses with $k=0$.

**Odd inputs congruent to 1 modulo 4.** Take $n\ge5$ and $s=n-4$, which is 1 or 5 modulo 8. In the unit sphere use the open patch

$$
U=\{(a,b,c)\in S^2:0<a<b<c<2a\}.
$$

It contains the direction $(5,6,7)$ and its boundary lies in finitely many great circles. Thus its normalized area $\sigma(U)$ is positive and its boundary has area zero. For a lattice point pointing into $U$, denote the integer coordinates by $a,b,c$ as well. Exactly one is odd, since their squared sum is 1 modulo 4. Call the odd one $z$, and call the other two $2x,2y$ in increasing order. Then $x<y$ and $y\le c/2<a\le z$. We have

$$
n=4(1+x^2+y^2)+z^2.
$$

The map is injective. Sorting $(2x,2y,z)$ recovers $(a,b,c)$. Ordinary sphere equidistribution on this single patch therefore supplies at least $(\sigma(U)+o(1))r_3(n-4)$ distinct witnesses at $k=1$. The ordering works for each of the three possible positions of the odd coordinate. This proves the lower bound on odd inputs.

**Even inputs.** Divide $n$ by four while it is divisible by eight. Write $n=4^t m$, where the terminal $m$ is 2, 4 or 6 modulo 8. Then $m-1$ is 1, 3 or 5 modulo 8. By Legendre, $m=1+x^2+y^2+w^2$ with $x\le y\le w$. Each such tuple yields a witness for $n$ at $k=t$ with $z=2^t w$. This map is injective. It gives positivity for every even $n$ and at least $r_3(m-1)/48$ witnesses. Here $m=2u$ or $4u$, which gives the stated uniform lower bound.

**Upper bound.** The substitution $d=2^k$ gives $P(n)\le A(n)$. In any representation with $8\mid n$, an odd $d$ would force $x^2+y^2+z^2\equiv7\pmod8$. Squares modulo eight are 0, 1 and 4, so this is impossible. Thus $d$ is even, and the equation forces $z$ even. Divide $n$ by four and both $d,z$ by two. This can be iterated without an order assumption. For even $n$ it injects the original tuples into representations of $m$ with the condition $y\le z$ dropped. For odd $n$ take $m=n$ and use the same upper count.

For each $0\le w<\sqrt m$ the integer $T=m-w^2$ is positive. There are at most $\tau(T)$ multipliers $e$ with $e^2\mid T$. For each, the number of remaining pairs is at most $r_2(T/e^2-1)$, with one pair when the argument is zero. Apply the divisor bound twice with $\delta=\varepsilon/2$, then sum over $w$. The result is $O_\varepsilon(m^{1/2+\varepsilon})$. Since $u\le m\le4u$, this finishes the proof.

## Finite search and reproduction

For $n\equiv1\pmod4$, a witness with $k=1$ has odd $z=2j+1$. Write $n=4h+1$. The remaining test is whether $s=h-1-j(j+1)$ is $x^2+y^2$ with $x\le y\le z$. The C++ checker marks sums of two squares and checks adjacent inputs in groups of 64. When $0\le s\le z^2$, every marked value gives an ordered witness. For any unresolved input it exhausts odd $z$ and possible $x$, checking $y$ with integer square root. The bitset size affects speed only. Inputs congruent to 3 modulo 4 always admit $k=0$ by the proof above.

The run at $10^{12}$ checked 250,000,000,000 inputs congruent to 1 modulo 4. It used the exhaustive fallback on 207 inputs and took 212.44 seconds on one Intel Core Ultra 7 265KF core with GCC 13.3. Through that inclusive bound, the complete list of inputs congruent to 1 modulo 4 with no $k=1$ witness is

$$
1,\ 25,\ 41,\ 77,\ 113,\ 257,\ 1397.
$$

Legendre’s criterion at $n-1$ gives a $k=0$ witness for six of these. The remaining value is $113=16(1+0^2+1^2)+9^2$. Thus the original positivity conjecture holds through the search bound, and 113 is the only odd input in that interval requiring $k\ge2$. Any counterexample to the original conjecture would have to be an odd $n>10^{12}$ with $n-1=4^a(8b+7)$ and $a\ge1$. The finite check and the ineffective theorem leave a gap between them.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic search.cpp -o /tmp/sun-search
/tmp/sun-search 1000000000000
curl -fsSLo /tmp/b275656.txt https://oeis.org/A275656/b275656.txt
curl -fsSLo /tmp/b275648.txt https://oeis.org/A275648/b275648.txt
python3 check_tables.py /tmp/b275656.txt /tmp/b275648.txt --sums 10000 1000000 100000000
```

The Python checker generates tuples in the forward direction and agrees term by term with both 10,000-entry OEIS tables. An independent Python search through $10^7$ also produced the same seven $k=1$ exceptions by tabulating the least feasible $y$ for each sum of two squares. [A275656 table](https://oeis.org/A275656/b275656.txt) · [A275648 table](https://oeis.org/A275648/b275648.txt)

[Balanced.lean](Balanced.lean) checks the parity, ordering, identity and recovery of the three coordinates used by the spherical patch. From a Mathlib environment for Lean 4.33.1, run `lake env lean /absolute/path/to/Balanced.lean`. The analytic inputs and the estimates in both theorems are paper proofs.

The LeftToSolve snapshot used here is `892bd6237a4acf5f6010e16cb2ce08862dd75f19`. Its merged finite subproblem covers $n\le200$. Earlier project work on A275648 already uses Legendre’s even-input argument and descent by powers of four. The proof above uses those observations and classical equidistribution to obtain multiplicity estimates. A search of the OEIS entries, Sun’s paper and its citing literature located no earlier statement of the two asymptotic results for these sequences. Priority remains unverified. [LeftToSolve finite-range proof](https://github.com/lefttosolve2/open-math-agents/blob/892bd6237a4acf5f6010e16cb2ce08862dd75f19/proofs/oeis-a275656.R1.H1.lean)

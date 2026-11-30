# Almost every 3-free Fibonacci sequence has a power-saving descent

Start with positive integers $b_0=x,b_1=y$. Obtain $b_{i+2}$ by removing all factors of 3 from $b_i+b_{i+1}$. Put $H_i=4b_i+7b_{i+1}$. The conjecture that every orbit eventually cycles remains open. Avila and Khovanova used a probabilistic model to support that conjecture. We prove a stopping-time result for the actual integer recurrence by counting the initial residue classes for every finite division itinerary. [Original recurrence](https://oeis.org/A370526) · [Avila and Khovanova, *Free Fibonacci Sequences*, §4](https://cs.uwaterloo.ca/journals/JIS/VOL17/Avila/avila4.pdf)

**Theorem.** For all sufficiently large $X$, all but $O(X^{2-1/400})$ of the integer pairs $1\le x,y\le X$ have
$$H_j < X^{-1/400}H_0$$
for some $j\le 2+2\lfloor(\log_3 X)/8\rfloor$. The constants are absolute. In particular, for each fixed $\epsilon>0$, the fraction reaching a pair of height below $\epsilon H_0$ tends to one.

There is also a one-dimensional version. Fix either initial coordinate to any positive integer prime to 3. Among values of the other coordinate up to $X$ prime to 3, only $O(X^{1-1/400})$ fail the same descent bound. This estimate is uniform in the fixed coordinate. The assertion concerns a descent from the initial height. Eventual periodicity would require control after that descent as well.

For pairs of integer polynomials with nonconstant ratio, the same height saving holds for almost every parameter, including almost every prime parameter. [Descent along polynomial families and its proof](polynomial-families.md)

## Counting the division patterns

Write the current pair as a column $(x,y)$. When both coordinates are units modulo 3, a division occurs either immediately or after a single ordinary addition. A block ends at that division. With exponent $k\ge1$, the two block matrices are
$$
D_k=\begin{pmatrix}0&1\\3^{-k}&3^{-k}\end{pmatrix},
\qquad
L_k=\begin{pmatrix}1&1\\3^{-k}&2\cdot3^{-k}\end{pmatrix}.
$$
The immediate case has $3\mid x+y$. The delayed case has $3\nmid x+y$ and $3\mid x+2y$. In either case the final pair is again a pair of units.

Consider a terminal pair of units $(u,v)$ specified modulo $M$, a positive power of 3. Its inverse starts modulo $3^kM$ are obtained by lifting $u$ to $U=u+Mj$ and setting $Z=3^kv$. In the immediate case the start is $(Z-U,U)$. In the delayed case it is $(2U-Z,Z-U)$. Each formula gives exactly $3^k$ distinct starts, one for each $0\le j<3^k$. The two cases are distinguished by $x+y$ modulo 3. Dividing the appropriate numerator by $3^k$ recovers a unit congruent to $v$ modulo $M$, so the exponent and the next residues are exact.

Induction gives exactly $4\cdot3^K$ residue pairs modulo $3^{K+1}$ for a specified word whose exponents sum to $K$. Relative to all unit pairs this is $3^{-K}$. Thus the two labels of exponent $k$ each carry weight $3^{-k}$, and weights multiply for finite words. Their total is $2\sum_{k\ge1}3^{-k}=1$.

For arbitrary positive starts, first perform two ordinary steps of the recurrence, recording the exponents $e,f\ge0$. The resulting coordinates are units. The same immediate inverse formula, now allowing exponent zero, gives $4\cdot3^{e+f+K}$ initial residue pairs modulo $3^{e+f+K+1}$. Relative to all pairs the weight is $(4/9)3^{-e-f-K}$. The first two exponents therefore have individual weights $(2/3)3^{-e}$ and $(2/3)3^{-f}$, independent of the following finite word under uniform residue counting.

## First moment and an integer-box bound

Summing the two matrices with their exact weights gives
$$
M=\sum_{k\ge1}3^{-k}(D_k+L_k)
=\begin{pmatrix}1/2&1\\1/4&3/8\end{pmatrix}.
$$
For the row $h=(4,7)$, $hM=(15/4,53/8)\le(53/56)h$ componentwise. Write $\lambda=53/56$. The total weighted height after $t$ blocks from a fixed nonnegative vector $v$ is $hM^tv\le\lambda^thv$. This identity follows by multiplying the finite-word weights. Infinite sums may be taken by monotone convergence of the nonnegative entries.

The starting sizes and the itinerary can be correlated. To obtain a bound independent of that correlation, observe that the pair after the two initial steps has height at most $3H_0$, since omitting both divisions gives the componentwise upper bound $(x+y,x+2y)$. It is therefore bounded componentwise by $3H_0(1/4,1/7)$. All block matrices have nonnegative entries. For $\alpha=39/40$, the weight of words whose matrix fails to send this dominating vector below $\alpha^tH_0$ is at most $6(\lambda/\alpha)^t=6(265/273)^t$, by the first moment. Every other word certifies descent for every start realizing it.

Let $J=e+f+K$. Under the exact itinerary weights,
$$
\mathbb E(3/2)^J=(4/3)^2\,2^t.
$$
Indeed, each preparatory exponent contributes $(2/3)\sum_{e\ge0}(1/2)^e=4/3$ and each block contributes $2\sum_{k\ge1}(1/2)^k=2$. Thus the weight with $J>4t$ is at most $(16/9)(32/81)^t$.

Take $t=\lfloor(\log_3 X)/8\rfloor$ and $Q=3^{4t+1}$. Every accepted pattern with $J\le4t$ is periodic in each starting coordinate modulo $Q$. Distinct patterns with the same block count describe disjoint sets. Their total residue proportion is their summed weight. A coordinate uniform on $1,\ldots,X$ differs in total variation from uniform modulo $Q$ by at most $Q/(2X)$, since every residue count differs from $X/Q$ by less than one. The product distribution differs by at most $Q/X\le3^{1-4t}$. It follows that the fraction of pairs failing the certified descent below $\alpha^tH_0$ is at most
$$
6(265/273)^t+(16/9)(32/81)^t+3^{1-4t}.
$$
The endpoint comes after two preparatory steps and at most $2t$ further steps. Each of $39/40$, $265/273$, $32/81$ and $3^{-4}$ has its 400th power strictly smaller than $3^{-8}$. Since $3^{8t}\le X<3^{8(t+1)}$, the height factor is eventually smaller than $X^{-1/400}$, and the displayed error is $O(X^{-1/400})$. This proves the theorem.

For the one-dimensional assertion, begin directly with a unit pair. Multiplication of both coordinates by a unit modulo $Q$ leaves every block word unchanged. This follows either from its inverse formulas or by multiplying integer seeds by any integer coprime to 3. Hence each unit row of a word's residue set contains the same number of pairs, as does each unit column. A uniform unit row or column has the same word distribution as the entire unit square. The preceding estimate applies with no two-step preparation and a smaller dominating vector. Restricting the varying integer to unit residues changes the finite-box approximation by at most a constant times $Q/X$. All constants are independent of the fixed coordinate.

## Two estimates sufficient for universal periodicity

Let $(X_i,Y_i)$ be the pairs at block boundaries, $L_i$ the indicator that block $i$ is delayed, and $Z_i=X_i+Y_i+L_iY_i$ its division numerator. Write $W_i=200X_i+91Y_i$. Suppose every orbit escaping all finite boxes satisfies the following two estimates.

1. On every sufficiently long prefix, $25\sum L_iW_i\le13\sum W_i$.
2. On infinitely many prefixes, $50\sum Y_{i+1}\le13\sum Z_i$.

The thresholds are 52% and 26%. The residue-class benchmarks for a fixed input size are 50% for the delayed branch and 25% for the conditional mean reciprocal divisor. The density theorem supplies no frequency bound along a single escaping orbit. Both displayed estimates for such orbits remain open.

Their implication is deterministic. The block identity is $200X_{i+1}+91Z_i=91X_i+291Y_i+L_iW_i$. Summing it and applying the two estimates gives
$$
1250 H_t +125\sum_{i<t} X_i+292\sum_{i<t}Y_i\le1250 H_0,
$$
where $H_t=4X_t+7Y_t$ here denotes the height at block boundaries. An escaping orbit cannot satisfy this on arbitrarily long prefixes. Every nonperiodic orbit escapes, since two occurrences of the same positive integer pair imply the same entire future and a bounded box contains only finitely many pairs. This proves the original periodicity statement from the two weighted estimates.

## Verification

The Lean files check the exact residue cardinality and its equivalence to following the original recurrence, including the two unrestricted initial steps. They also check the matrix and exponent moments, the exact rational margins, the contraction, the finite-word Markov inequality, the real matrix representation of the original orbit, and invariance under scaling by units. The passage to growing integer boxes, the exponent-tail estimate and the final asymptotic bounds are proved above. The Python check independently compares residue multiplicities with forward iteration, tests fixed rows and columns, and verifies the numerical inequalities using exact fractions.

With the repository's pinned formal-conjectures checkout and Mathlib cache, run the following from this directory. Set FC to the absolute path of the checkout. The scratch directory gives the registry statement its official import name.

```sh
set -eu
here=$PWD
work=$(mktemp -d)
mkdir "$work/OMAStatements"
cp ../../statements/oeis-a370526.lean "$work/OMAStatements/S_oeis_a370526.lean"
cp "$here"/*.lean "$work/"
cd "$FC"
lake env bash -ec '
  cd "$1"
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in OMAStatements/S_oeis_a370526 Cylinders Path Itinerary Orbit PreludeBlocks Moment Bounds Rays Dynamics; do
    lean -o "$module.olean" "$module.lean"
  done
  lean Audit.lean
' _ "$work"
python3 "$here/verify.py"
```

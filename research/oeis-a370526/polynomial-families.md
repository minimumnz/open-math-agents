# Descent along polynomial families of 3-free Fibonacci seeds

Let $P,Q$ be fixed integer polynomials, eventually positive on positive integers, with $W=PQ'-QP'\ne0$. Start the 3-free Fibonacci recurrence at $(P(n),Q(n))$. Each step adds the last two terms and removes all powers of three from the sum. Write $H_j=4b_j+7b_{j+1}$. [Definition and earlier box theorem](README.md)

**Theorem.** Put $d=\deg W$. If $d>0$, set $\delta=1/(400(3d+1))$. If $d=0$, set $\delta=1/400$. Among $1\le n\le X$, apart from $O_{P,Q}(X^{1-\delta})$ exceptions (including any initially nonpositive seeds), there is a time
$$
j\le 2+2\lfloor(\log_3 X)/8\rfloor,\qquad H_j < X^{-1/400}H_0.
$$
This includes all affine lines of nonconstant direction, the polynomial curve $(n,n^2)$, and pairs that have a common polynomial factor. The two parameter exponents have different roles. The height saving is the same in every family. The exceptional count depends on the degree of the Wronskian.

The condition on direction matters. For $3\nmid n$, a start $(n,n)$ repeats the cycle $n,n,2n$. The initial height is the minimum on its cycle, so it never satisfies the stated strict descent. The earlier box count alone cannot control a set containing only one seed pair per parameter.

## A residue set certifies descent

Take $t=\lfloor(\log_3 X)/8\rfloor$, $k=4t+1$ and $M=3^k$. In the proof of the box theorem, retain the two preparatory steps and $t$ division blocks. Keep only words of total exponent at most $4t$ whose block matrix takes the universal dominating vector $3(1/4,1/7)$ to a vector of height less than $(39/40)^t$. The union of their residue classes modulo $M$ certifies a descent by this factor for every positive representative, regardless of its coordinates' relative sizes. Its complement $D$ satisfies
$$
|D|/M^2 \le 6(265/273)^t+(16/9)(32/81)^t \ll X^{-1/400}.
$$
For sufficiently large $X$, $(39/40)^t<X^{-1/400}$. Multiplication of both initial residues by any unit modulo $M$ preserves $D$. Indeed it preserves the exact exponents, the direct or delayed label, and the reduced outputs up to the same multiplication at each successive residual modulus. The matrix test depends only on the word. This applies to the two preparatory exponents including zero. [Finite-word estimate and residue calculation](README.md)

## Counting parameters over one output

For a parameter $n$ and a unit $u$ modulo $M$, map $(n,u)$ to $(uP(n),uQ(n))$ modulo $M$. Call $n$ regular at level $h$ if $3^h\nmid W(n)$, where $1\le h\le k$. Each fixed output has at most $3^{3h}$ regular preimages.

To see this, consider two preimages $(n,u)$ and $(m,v)$ whose parameters agree modulo $3^h$. Eliminating the unit scale gives
$$
P(n)Q(m)-Q(n)P(m)\equiv0\pmod{3^k}.
$$
Taylor expansion over the integers factors the left side as $(m-n)(W(n)+(m-n)c)$ for some integer $c$. The second factor is congruent to $W(n)$ modulo $3^h$. Regularity gives $m\equiv n\pmod{3^{k-h}}$. For each of the $3^h$ starting residue classes modulo $3^h$, there are therefore at most $3^h$ parameter choices in the fiber. At any one such parameter, at least one of $P(n),Q(n)$ is not divisible by $3^h$, since otherwise $W(n)$ would be. Two possible multipliers at this parameter must agree modulo $3^{k-h}$, giving at most $3^h$ choices. Multiplying these counts gives the asserted bound. [Lean proof of the fiber bound](Fibers.lean)

Every regular parameter with output $(P(n),Q(n))\in D$ gives $2M/3$ preimages over $D$ by unit scaling. Dividing the fiber bound by that number, and then by $M$, bounds the proportion of exceptional regular parameters by
$$
(3/2)\,3^{3h}|D|/M^2.
$$
[Lean proof of the finite counting inequality](Transfer.lean)

## Counting critical residues

If $d=0$, take $h=1+v_3(W)$. There are no critical parameters for this fixed $h$ once $k\ge h$. This gives the asserted power saving for constant nonzero Wronskian.

For $d>0$, put $r=1+v_3(\operatorname{lc}(W))$ and $l=\lfloor(h-r)/d\rfloor$ for $h\ge r$. The solutions of $3^h\mid W(n)$ occupy at most $d$ residue classes modulo $3^l$. Here is the integral polynomial argument. Suppose a polynomial $F$ of degree $d$ vanishes modulo $3^{r+dl}$ at $d+1$ arguments distinct modulo $3^l$. Divide $F(T)-F(n_0)$ by $T-n_0$. At the other $d$ arguments, the removed factor has valuation less than $l$, so the quotient vanishes modulo $3^{r+(d-1)l}$. The leading coefficient stays the same. Inducting down to a constant shows $3^r\mid\operatorname{lc}(F)$. This contradicts the choice of $r$ for $F=W$. The proportion of critical parameters is therefore at most $d3^{-l}\ll_{P,Q}3^{-h/d}$. [Lean proof by polynomial division](Sublevel.lean) · [Lean residue-class count](Transfer.lean)

Choose $h=\lfloor d\log_3 X/(400(3d+1))\rfloor$. For large $X$, $r\le h\le k$. The critical bound and the regular bound are both $O_{P,Q}(X^{-\delta})$. Uniform $1\le n\le X$ differs from uniform residues modulo $M$ by at most $O(M/X)=O(X^{-1/2})$ in total variation. Adding the finitely many initially nonpositive seeds proves the theorem.

**Prime parameters.** The same descent holds for a proportion tending to one of the primes $n\le X$. There are $O_{P,Q}(X^{1-\delta})$ exceptional integers altogether, whereas the prime number theorem gives $\pi(X)\sim X/\log X$. No distribution of primes in growing residue classes is needed.

These estimates control one descent in height. Eventual periodicity for all positive pairs is still open. Avila and Khovanova's probabilistic discussion supplies background on the original question. [*Free Fibonacci Sequences*, §4](https://cs.uwaterloo.ca/journals/JIS/VOL17/Avila/avila4.pdf)

## Reproduction

With the repository's pinned Mathlib environment (set FC to that checkout), run the following from this directory. The four Lean modules verify the polynomial congruences and finite counting results above. The choice of cutoff and the passage to integer parameters are the written argument. The Python script independently enumerates fibers and critical residues modulo every power of three through 243 for seven families and runs the original recurrence on 6,561 positive parameters per family.

```sh
set -eu
here=$PWD
work=$(mktemp -d)
cp "$here"/{Projective,Fibers,Sublevel,Transfer,CurveAudit}.lean "$work/"
cd "$FC"
lake env bash -ec '
  cd "$1"
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in Projective Fibers Sublevel Transfer; do
    lean -o "$module.olean" "$module.lean"
  done
  lean CurveAudit.lean
' _ "$work"
python3 "$here/verify_curves.py"
```

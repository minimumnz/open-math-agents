# Prime barriers in Rémy Sigrist's greedy multiplication table

Start the row and column lists with 1. Alternately append the least positive integer that keeps all products of one row and one column distinct. The conjecture is that every positive integer appears in the table. The row and column entries interleaved are A360613. Their products are A360633. [Original conjecture](https://oeis.org/A360633) · [Defining sequence](https://oeis.org/A360613)

## An unconditional result

**Every prime $p$ occurs by position $p+1$ in the interleaved sequence, and every term before its occurrence is smaller than $p$.** Positions here start at 1. In particular the prime subsequence is exactly the primes in increasing order. The first time any term is divisible by $p$, it is $p$ itself.

Indeed, until the first entry at least $p$, no old product is divisible by $p$, so appending $p$ on either turn cannot cause a collision with an old product. Products along the new line are distinct because the opposing axis has distinct positive entries. Greedy minimality now makes the first entry at least $p$ equal to $p$. To see that this first crossing occurs in time, note that all entries except the duplicated initial 1 are distinct, even across the axes. If the first $p+1$ entries were below $p$, positions 2 through $p+1$ would give $p$ distinct positive integers below $p$, which is impossible. [Lean proof](../../reductions/oeis-a360633.R2.lean)

**Quantitative coverage.** Write $R(x),C(x)$ for the numbers of row and column entries at most $x$, and $T(x)$ for the number of distinct positive integers up to $x$ represented in the table. Then
$$
R(x),C(x)\ \ge\ \left\lfloor\frac{\pi(x)+2}{2}\right\rfloor\quad(x\ge2),
\qquad
T(x)\ \gg\ \frac{x\log\log x}{\log x}
\quad(x\text{ sufficiently large}).
$$
To prove the first inequality, stop when the largest prime at most $x$ is selected. All entries so far are at most $x$. All $\pi(x)$ primes have appeared, together with the initial two ones. The turns alternate. For the second inequality, the prime number theorem gives $C(y),R(y)\gg y/\log y$. Count the cells with row entry $a\le\sqrt{x}$ and column entry at most $x/a$. Their products are distinct, hence
$$
T(x)\ge\sum_{a\le\sqrt{x},\,a\text{ a row}} C(x/a)
\gg \frac{x}{\log x}\sum_{a\le\sqrt{x},\,a\text{ a row}}\frac1a.
$$
By partial summation the last sum is $R(\sqrt{x})/\sqrt{x}+\int_1^{\sqrt{x}}R(t)t^{-2}\,dt\gg\log\log x$. The Lean proof includes the finite prime-position count used here. The asymptotic deduction is given in this paragraph. [Finite counting and axis lemmas](Growth.lean)

Both axes are strictly increasing. A collision that excluded an integer on a past turn still excludes it on all later turns of the same side. Thus the next choice cannot decrease. A repeated choice would duplicate a product with 1. In particular the $n$-th row and the $n$-th column are at least $n$. For each target $m$, coverage is determined by its first $m$ rows and $m$ columns. [Lean proof of the finite decision window](Growth.lean)

## A reduction using four prime exponents

Call a number normalized if the exponents of $2,3,5,7$ in it are multiples of $3,2,2,2$ respectively. Equivalently it has the form $8^a9^b25^c49^d u$, where $\gcd(u,210)=1$. Each positive integer has a unique expression $v(2^i7^j)(3^k5^l)$ with $v$ normalized, $0\le i<3$ and $0\le j,k,l<2$. The following three questions suffice for the original conjecture.

1. For every normalized row entry $a$, do all six numbers $a2^i7^j$ occur as row entries?
2. For every normalized column entry $b$, do all four numbers $b3^k5^l$ occur as column entries?
3. Does every normalized composite $v$ occur as a product of a normalized row and a normalized column?

For $v=1$ the initial cell works. For prime $v$ the prime-barrier theorem gives the cell $(1,v)$ or $(v,1)$. The third question supplies the two factors in all other cases. The first two questions restore the omitted digits on their respective axes. The set of normalized targets has natural density $5/16$. At each prime $p$, the density with exponent a multiple of $j$ is $(1-1/p)/(1-p^{-j})$. For these four primes the factors are $4/7,3/4,5/6,7/8$. Their product gives the density by the Chinese remainder theorem, first truncating the exponents and then bounding the tails. [Official reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/159740)

The choice of digits comes from the early terms. The rows contain $1,2,4$ and the columns contain $8$. The columns contain $1,3$ and the rows contain $9$, likewise for $5$ and $25$. The rows contain $1,7$ and the columns contain $49$. There is also a structural reason to try these properties. Assume the conjecture and restrict factorizations to numbers supported on any finite set of primes. Their exponent vectors give a unique additive factorization of the nonnegative orthant. The one-axis case of Theorem 6.1 of Rao, Yang and Zhang then gives complete low-digit blocks on the side with the initial consecutive powers and zero low digits on the other side. This argument explains the choice of hypotheses under full coverage. Establishing the hypotheses directly for the greedy sequence remains open. [Rao, Yang and Zhang, *Characterization of complementing pairs*, Theorem 6.1](https://arxiv.org/abs/2005.09204)

## Reproducing the finite census

**Finite result.** The run with candidate limit 5,000,000 generated 736,729 rows and 736,729 columns, ending at 4,999,999 and 4,999,992 respectively. Direct multiplication found every target from 1 through **4,999,992** exactly once. All four exponent-digit tests passed, including all block members within their own axis frontier. The first 10,000 alternating entries matched Sigrist’s published values.

The program recomputes the greedy choices from the two initial ones. When testing a candidate $m$ larger than the last entry on its side, it asks whether $mb=ac$ with an old same-side entry $a<m$ and opposing entries $b,c$. On cancelling the two ratios this is equivalent to
$$
m=gu,\quad a=gv,\quad b=dv,\quad c=du,\qquad 0<v<u.
$$
It enumerates divisors $u$ of $m$ and quotients $d$ for opposing entries divisible by $u$, and tests the possible $v$ using sorted lists of multiples. This avoids storing the whole multiplication table. At the end a separate pass forms the products in the reported range, checks each for uniqueness, and tests the four digit patterns. The optional OEIS data file is only used to compare the initial terms after generation. The arithmetic equivalence behind the search is verified in Lean. The C++ enumeration is a separate finite computation. [Ratio lemma](Ratios.lean) · [Census program](census.cpp)

```sh
c++ -O3 -std=c++17 -Wall -Wextra census.cpp -o /tmp/greedy-product-census
/tmp/greedy-product-census 5000000
```

To also compare the 10,000 published terms, pass the local path to [Sigrist's A360613 table](https://oeis.org/A360613/b360613.txt) as the second argument. Set FC to the absolute path of the registry's pinned formal-conjectures checkout, with the matching Mathlib cache, and run the following to rebuild the registry statement and reduction, check the supplementary lemmas, and print their axiom dependencies.

```sh
bash verify.sh
```

The specifications of the greedy sequence and the original conjecture come from the registry. The foundational prefix and collision lemmas in the reduction are adapted with credit from @pankovpv. [Earlier reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/156351)

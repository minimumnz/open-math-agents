# Two-digit structure of the greedy factorial-base sequence

Rémy Sigrist's sequence chooses the least integer larger than its last term that adds to its running sum without a factorial-base carry. Sigrist observed that the partial sum sometimes reaches a factorial minus one and conjectured infinitely many such events. Call the terms from $j!$ inclusive to $(j+1)!$ exclusive **stage $j$**, for $j\ge1$. [OEIS A279732](https://oeis.org/A279732)

**Theorem.** Every stage begins with $j!$. For $j\ge2$, every term in stage $j$ has the form $qj!+e(j-1)!$ with $1\le q\le j$ and $0\le e<j$. There is an integer $r_j\ge0$ such that the partial sum at the end of the stage is
$$
S_j=(j+1)!-1-r_j j!.
$$
The integer recurrence below computes both $r_j$ and the exact number of terms. Thus for each $k$, all sufficiently late partial sums are $-1$ modulo $k!$, and every sufficiently late term is divisible by $k!$. The conjecture asks for $r_j=0$ infinitely often.

### Computing one stage

Put $T_b=b(b+1)/2$. Let $r_0=0$. On input $r=r_{j-1}$, repeatedly take the unique $b_i\ge1$ with $T_{b_i}\le r<T_{b_i+1}$ and replace $r$ by $r-T_{b_i}$ until it is zero. Set
$$
d=\#\{i\},\qquad A=\sum_{i=1}^d b_i,\qquad C=\sum_{i=1}^d i b_i.
$$
All three are zero for empty input. Choose $h$ with $T_h\le j-C<T_{h+1}$. Then
$$
r_j=j-C-T_h,\qquad N_j-N_{j-1}=h+A,
$$
where $N_0=0$ and $N_j$ counts all terms through stage $j$. In particular $0\le r_j\le h$.

### Proof

At the start of stage $j\ge2$, induction gives unused capacity of $r_{j-1}$ in digit $(j-1)!$, with all less significant digits full. The leading digit at $j!$ has capacity $j$. The least admissible term after the previous stage is $j!$. To see the greedy order thereafter, hold its leading coefficient $q$ fixed. With lower capacity $x$, the lower coefficients in this block are successively $0,1,\dots,b$, where $T_b\le x<T_{b+1}$. Each one fits when it is used, and after $b$ the remaining $x-T_b\le b$ prevents the next larger coefficient. Increasing $q$ starts a fresh block at zero. This reasoning requires enough leading capacity to clear the lower digit, as established below.

The first $d$ blocks consume $T_d+C$ leading units. Once the lower digit is full, subsequent blocks each contain only the plain term $qj!$. The total leading consumption through block $h\ge d$ is therefore $T_h+C$. Maximality of $h$ leaves $r_j\le h$, too little for the next block. Smaller digits are full, so no term below $(j+1)!$ can follow. The next factorial fits because its digit is still empty. Counting the extra terms gives $h+A$. Subtracting the one remaining digit deficit from the fully saturated string gives the displayed $S_j$. Stage 1 consists of the term 1, in agreement with the recurrence.

To verify the leading budget, let $B=d+A$ be the number of terms in the lower-clearing blocks and $D=T_d+C$ their leading cost, on input $x$. We claim $B(x)\le2x$ and $D(x)\le4x$. Both vanish at zero. For $x=T_b+u>0$ we have $u\le b\le T_b$. Removing the first block gives
$$
B(x)=1+b+B(u),\qquad D(x)=1+b+B(u)+D(u).
$$
The induction inequalities follow from $1+b\le2T_b$ and $1+b+2u\le4T_b$. For $j\ge32$, the preceding remainder satisfies $r_{j-1}\le h_{j-1}$ and $T_{h_{j-1}}\le j-1$. If $r_{j-1}<8$ then $4r_{j-1}<32$. Otherwise $8r_{j-1}\le r_{j-1}^2\le h_{j-1}^2<2j$. In both cases $D(r_{j-1})\le j$. For stages 1 through 31 the successive required budgets are
```
0 0 2 2 0 6 0 2 2 6 2 0 6 0 7 2 0 6 0 7 2 13 0 6 0 7 2 13 0 2 2
```
Each fits its stage. This completes the induction, including the availability of every term in each lower-clearing block.

A factorial-minus-one sum for $k\ge2$ must occur at the end of stage $k-1$. Earlier stages have sums below $(k-1)!$, and the first term of stage $k$ alone is already too large. Once the sum reaches $k!-1$, its lower digits are all full and the next admissible term is at least $k!$. This proves the equivalence to zero remainders.

### Counting terms

The inputs in the triangular decomposition decrease by at least a factor of two at each step, because $u\le b\le T_b$. Hence $b_i\le\sqrt{2x}\,2^{-(i-1)/2}$, so both $A(x)$ and $C(x)$ are $O(\sqrt{x})$. Since $r_{j-1}=O(\sqrt{j})$, the formula for $h$ gives $h=\sqrt{2j}+O(1)$. There are $\sqrt{2j}+O(j^{1/4})$ terms in stage $j$, and summation gives
$$
N_j=\frac{2\sqrt2}{3}j^{3/2}+O(j^{5/4}).
$$

### Reproduction and verification

[FactorialPacking.lean](FactorialPacking.lean) constructs the integer recurrence in Lean and proves that every stage has sufficient clearing budget, including the 31 initial cases. [FactorialDigits.lean](FactorialDigits.lean) checks the divisibility forced by a saturated block, its persistence under carry-free addition, and the exact two-digit eligibility criterion against the registry definition. The full identification of the greedy trajectory with the recurrence is proved above in writing. [verify.py](verify.py) independently constructs the least admissible full integer from its digits and compares every stage boundary and count through stage 500. Its 12,237 terms reproduce all 25 hit indices listed in the OEIS comments. [census.cpp](census.cpp) uses 64-bit integers and compares exact triangular products after estimating each precomputation root. It checks the available budget at every stage.

```sh
python3 verify.py
c++ -O3 -std=c++17 census.cpp -o census
./census 1000000000 > hits.csv
sha256sum hits.csv
```

| Last stage examined | Number of hits | Last hitting stage | Index of its final term |
|---:|---:|---:|---:|
| 1,000 | 28 | 869 | 27,838 |
| 10,000 | 60 | 9,614 | 982,016 |
| 100,000 | 144 | 99,712 | 31,515,598 |
| 1,000,000 | 387 | 997,647 | 972,175,811 |
| 10,000,000 | 987 | 9,970,471 | 30,252,930,759 |
| 100,000,000 | 2,640 | 99,948,784 | 952,033,652,673 |
| 1,000,000,000 | 7,762 | 999,738,302 | 29,975,457,126,283 |

The SHA-256 of the CSV, including its header, is `b5403924b774c55dc0f38e80d80cff53ee1adec815b6c319e71cddf6926a1643`. The infinitude of the hits remains open.

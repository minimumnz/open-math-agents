#set page(margin: (x: 22mm,y: 19mm))
#set text(size: 10.5pt)
#set par(justify: true)
#align(center)[#text(size: 16pt,weight: "bold")[Incompatible divisor records at the zero endpoint]]
#align(center)[30 November 2026 · OEIS A384669 and A168264]

For a positive integer $n=product p_i^(e_i)$ define $f_x(n)=sum e_i^x$ and let $A_x$ consist of strict records of $f_x$ in natural order. Let $B$ consist of integers $n$ for which the divisor count $tau(n^k)$ eventually exceeds $tau(m^k)$ for every positive $m<n$. In June 2025 Hal M. Switkay conjectured that the sequences $A_x$, indexed in increasing order, converge termwise to $B$ as $x$ decreases to zero. We exhibit infinitely many terms of $B$ that appear in none of the sequences $A_x$ for $0<x<1$. The finite part of the proof uses a short exhaustive integer calculation.

*The construction.* For a list $E=(e_1,dots,e_l)$ write $c(E)=product_(i=1)^l p_i^(e_i-1)$ with $p_i$ the $i$-th prime. Use the lists
$ E=(9,6,5,4,3, underbrace(2 comma dots comma 2,14)), quad F=(12,5,4,3,3,3, underbrace(2 comma dots comma 2,13)). $
Here the number below each brace specifies the number of copies of 2. The two cofactors are
#align(center)[#raw("S = 5489383369577814070282003044960000")\
#raw("T = 5437103527962787269612650635008000")]
They satisfy $T=c(F)<c(E)=S$. Take any primorial $R=product_(i=1)^r p_i$ containing the first 19 primes with $p_(r+1)>S$. For example take the product of all primes at most $S$. Set $N=R S$ and $M=R T$.

*Records of divisor polynomials.* For a list of exponents $G$, put $D=product_(e in G) e$ and $a=D sum_(e in G)(1/e-1)$, with positions counted separately. Appending ones changes neither statistic. For an integer $n$ with $r$ distinct primes and exponent list $G$, the degree, leading coefficient and next coefficient of $tau(n^k)=product_(e in G)(e k+1)$ are $r$, $D$ and $r D+a$, respectively.

An integer $m<N$ has at most $r$ prime factors counted distinctly, since even the product of the smallest $r+1$ exceeds $N$. If it has fewer than $r$, its polynomial has smaller degree. If it has exactly $r$, order its exponents decreasingly and assign them to the first $r$ primes. This minimizes the integer for the given exponents. Replacing a prime by a smaller unused one decreases the product, and exchanging an inverted pair of exponents cannot increase it. The resulting integer is $R c(G)<=m$, hence $c(G)<S$. Removing terminal ones from $G$ does not change the cofactor or the statistics.

Among all these canonical cofactors strictly below $S$, the largest pair $(D,a)$ in lexicographic order is $(53084160,-582156288)$, attained uniquely at $T$. At $S$ the pair is $(53084160,-580681728)$. Thus $N$ beats every earlier integer in degree or in one of the first two coefficients. Each comparison holds for every sufficiently large $k$, and there are only finitely many $m<N$. Consequently $N in B$.

*Verification of the finite maximum.* Start at cofactor 1 with $(D,a)=(1,0)$. At successive primes append a positive cofactor exponent $b$ no larger than its predecessor, retaining the new cofactor $s p^b$ exactly when it is strictly less than $S$. The new pair is $(D(b+1),a(b+1)-D b)$. Visit the current node before extending it, counting also every possible stopping point. Every canonical cofactor occurs once by unique factorization. The initial upper bound for $b$ is the binary length of $S$, and the prime list suffices because its product exceeds $S$. This visits 1,640,479 nodes. The accompanying Python script checks both cofactors, the exact maximum, and the coefficient inequality on the next page using arbitrary-precision integers.

#pagebreak()
*The competing power sums.* Put $u=2^x$ and $v=3^x$ with $0<x<1$. Cancel common terms to obtain
$ f_x(N)-f_x(M)=9^x+6^x+2^x-12^x-2 dot 3^x
= v^2+(u-u^2-2)v+u. $
For fixed $1<u<2$, the derivative of this quadratic at $v>=u$ is at least $3u-u^2-2=(u-1)(2-u)>0$. Put $z=2^(x/5)>1$. From $3^5<2^8$ we have $u<=v<z^8$, and $u=z^5$. At $v=z^8$ the negative of the quadratic is
$ H(z)=z^18+2 z^8-z^16-z^13-z^5. $
Expand $H(1+t)$ in powers of $t$. Its constant and linear coefficients vanish. In ascending order the coefficients from degree 2 through degree 18 are
#align(center)[#raw("1, 72, 660, 3024, 8896, 18684, 29603, 36465, 35464,")\
#raw("27378, 16731, 8007, 2940, 800, 152, 18, 1.")]
Thus $H(z)>0$ for $z>1$ and $f_x(N)<f_x(M)$ throughout the interval. Since $M<N$, we have $N in B$ and $N in.not A_x$ for each $0<x<1$. The index of $N$ in the increasing sequence $B$ is finite, so the term at that fixed index cannot eventually equal $N$. Infinitely many primorials satisfy the construction, producing infinitely many distinct omissions. In fact every one of them is absent from $A_x$ for every real $x$. At $x<=0$ all records are primorials, and at $x>=1$ all are powers of two, as shown in the companion note.

*Why agreement is plausible on small examples.* For a fixed number of distinct primes the linear coefficient in the expansion of $f_x$ at zero is $sum log e=log D$. The divisor polynomial also first compares $D$. The two procedures differ at a tie. The quadratic Taylor coefficient is $1/2 sum (log e)^2$, while the divisor polynomial next compares $D sum 1/e$. The pair above realizes this difference at an actual record.

*Sources and scope.* The endpoint conjecture appears in #link("https://oeis.org/A384669")[OEIS A384669]. The eventual divisor-record sequence and its polynomial characterization appear in #link("https://oeis.org/A168264")[OEIS A168264]. This counterexample concerns the zero endpoint. It refutes the conjunction in the registered problem.

#pagebreak()
*Independent kernel certificate.* The formal proof also checks the finite inequality needed for the disproof, using a different algorithm that does not require sorting a cofactor’s exponents. For each prime $p<=109$ take $H_p=max_(0<=b<=112)(b+1)^6/p^b$. A cofactor less than $S<2^113$ has every exponent at most 112. Direct integer arithmetic gives the exact budget
$ S/(53084160)^6 product_(p<=109) H_p = 7035/4096, $
with the product taken over primes. If the cofactor has divisor count at least 53,084,160, its product of local ratios cannot fall below the reciprocal of this budget. At every small prime, the ratio $(b+1)^6/(p^b H_p)$ is at most one. At every prime $p>=110$ with $b>=1$, the inequality $b+1<=2^b$ gives $(b+1)^6/p^b<=64/110$. Even one such factor exhausts the available budget, since $7035 dot 64<4096 dot 110$. This proves that only small primes can occur.

For each small prime the program certifies the exact maximal ratio and lists each exponent whose individual loss fits the budget. A recursive search over the resulting choices drops a branch as soon as its cumulative ratio is too small. At every surviving leaf it checks the integer size and the two score coefficients. Lean verifies completeness of every local table, of the branch pruning, and of the passage from arbitrary integers to the cofactor test. It then verifies the strict real inequality and derives the negation of the registered termwise limit. The companion document #emph[Prime exponents in records of a power sum] supplies the positive results for the remaining record families.

#set page(margin: (x: 22mm,y: 19mm))
#set text(size: 10.5pt)
#set par(justify: true)
#align(center)[#text(size: 16pt,weight: "bold")[Prime exponents in records of a power sum]]
#align(center)[30 November 2026 · Companion to #emph[Incompatible divisor records at the zero endpoint]]

For real $x$ let $A_x$ be the strict record locations of $f_x(n)=sum_(p divides n) v_p(n)^x$, where the sum is over prime divisors. We establish three assertions from #link("https://oeis.org/A384669")[Switkay’s A384669 entry] and answer its questions about intersections with highly and deeply composite numbers. For $0<x<1$, writing $e_p=v_p(n)$, our principal estimate along the records $n in A_x$ is
$ e_p/e_q -> (log q/log p)^(1/(1-x)) $
for any fixed distinct primes $p,q$. The companion disproof deals with a different assertion, the proposed right limit at zero.

*Divisibility of all sufficiently late records.* Fix $0<x<1$, a prime $p$ and an integer $E>=0$. Consider records with $e_p<=E$. Choose an integer $t$ with $t^x>E^x+1$. If a prime $q>p^t$ divides such a record, replacing one copy of $q$ by $p^t$ decreases the integer. The gain at $p$ is at least $t^x-E^x>1$, including when $p$ was absent. The loss at $q$ is at most 1 by concavity of $u^x$, using $0^x=0$. The score increases, contrary to the strict record property. Consequently all prime divisors of these records lie in the fixed finite set of primes at most $p^t$.

If this family of records is infinite, some fixed prime $q!=p$ has exponent $F$ tending to infinity along a subsequence. Choose a fixed positive integer $h$ with $q^h>p$. Replace $h$ copies of $q$ by one $p$. The gain at $p$ is at least $(E+1)^x-E^x>0$, whereas the loss $F^x-(F-h)^x$ tends to zero. For large $F$ this produces a smaller integer with higher score. Therefore $e_p$ tends to infinity along the records for every fixed prime. Every fixed positive integer divides all sufficiently late records. Infinitely many records exist since $f_x(2^j)=j^x$ is unbounded.

*Relative exponents.* Fix positive integers $h,k$ with $q^k<p^h$. At a sufficiently late record replace $h$ copies of $p$ by $k$ copies of $q$. Strictness gives
$ e_p^x-(e_p-h)^x > (e_q+k)^x-e_q^x. $
Both exponents tend to infinity. The two sides are asymptotic respectively to $x h e_p^(x-1)$ and $x k e_q^(x-1)$ by the mean value theorem. It follows that the upper limit of $e_p/e_q$ is at most $(h/k)^(1/(1-x))$. The ratios $h/k$ can decrease to $log q/log p$. Interchanging $p$ and $q$ bounds the lower limit and proves the displayed estimate.

*Finite intersections.* If $0<x<y<1$ and there are infinitely many common records, the ratios $v_2/v_3$ on them must tend to two distinct powers of $log 3/log 2>1$. This is impossible. At $x=0$ the score counts distinct primes and its strict records are the primorials including 1. At $x=1$ the score counts primes with multiplicity and its records are the powers of two. The interior valuations just proved rule out infinite intersection with either endpoint. The two endpoint sequences themselves meet only at 1 and 2.

#pagebreak()
*The left limit at one.* For every fixed integer cutoff there are finitely many comparisons. Near 1 all strict inequalities between distinct values of $Omega(n)=f_1(n)$ persist. In $[2^k,2^(k+1))$ the largest possible $Omega$ is $k$. The only numbers attaining it are $2^k$ and, for $k>=1$, $3 dot 2^(k-1)$. Indeed replacing a 2 by a prime at least 5, or replacing two 2s by primes at least 3, increases $2^k$ by a factor greater than 2. The power of two starts this block with a strict record at $x=1$ and hence also just below 1. For $k>=2$ its one competitor has score $(k-1)^x+1>k^x$ for $0<x<1$ by strict concavity. For $k=1$ the scores at 2 and 3 coincide. Thus, up to every fixed cutoff, the records just below 1 are exactly the powers of two and the numbers $3 dot 2^j$ other than 3. Applying this to the cutoff at each prescribed term proves termwise convergence.

*The actual right limit at zero.* For a fixed cutoff, the differences $f_x(n)-f_x(m)$ are finite sums of exponentials, hence each is identically zero or has a stable sign just to the right of zero. Every primorial beats every earlier integer at $x=0$ by its number of distinct primes, so any given finite collection of primorials remains in $A_x$ for sufficiently small positive $x$. The $j$-th term is therefore bounded near zero for each $j$, and stabilization on that finite interval proves the termwise limit exists. To compute its ordering, compare the moment vectors with coordinates $sum_(p divides n) (log e_p)^j$ in increasing $j$, counting each summand as 1 when $j=0$. This is the order of the Taylor coefficients at zero. If there are $h$ distinct exponent bases across a pair of signatures, the moments through $j=h-1$ determine whether the signatures are identical, by the Vandermonde determinant on their distinct logarithms. The companion example separates this limit from A168264.

*Highly composite numbers.* No fixed real $x$ gives infinitely many highly composite terms of $A_x$. For an interior $x$, suppose there were such a subsequence. Both $e_p,e_q$ tend to infinity. For $q^k<p^h$, maximality of the divisor count of $n$ against $n q^k/p^h$ implies
$ (e_p+1)(e_q+1) > (e_p-h+1)(e_q+k+1). $
Expansion gives $k(e_p+1)<h(e_q+k+1)$. Taking rational approximations from above and then exchanging $p,q$ forces $e_p/e_q->log q/log p$. For $p=2,q=3$ this contradicts the interior exponent estimate.

For $x<=0$, each prime contributes at most one and each primorial attains its prime count, so the records are exactly the primorials. A primorial ending in $q>=5$ can be reduced by replacing $q$ by four. This preserves the divisor count, since the exponent of 2 increases from one to three while one prime disappears. For $x>=1$, every score is at most $Omega(n)^x$ and $2^k$ attains $k^x$. Hence the records are the powers of two. For $k>=3$ the earlier integer $3 dot 2^(k-2)$ has $2(k-1)>=k+1$ divisors.

#pagebreak()
*Deeply composite numbers.* The same finiteness holds for the #link("https://oeis.org/A095848")[deeply composite numbers A095848]. The defining comparison for $n$ versus an earlier $m$ is determined by the least positive integer dividing precisely one of them. Its term dominates the difference of the two divisor-power sums as the power tends to negative infinity. A deep record must own that least differing divisor for every earlier $m$.

On a hypothetical common subsequence with an interior $A_x$, use again $m=n q^k/p^h<n$. For large $n$, the smallest divisor lost is exactly $p^(e_p-h+1)$, and the smallest gained is $q^(e_q+1)$. Indeed the exponent at the changed prime must reach at least the indicated value, and the pure power already works. Thus $p^(e_p-h+1)<q^(e_q+1)$, giving
$ (e_p-h+1) log p < (e_q+1) log q. $
Both exponents diverge. This bounds the upper limit of $e_p/e_q$ by $log q/log p$. Reversing the roles using a fixed exchange in the opposite direction gives equality, contradicting the interior exponent estimate at 2 and 3. In the primorial family all terms from 30 on lack 4, whereas 12 has all divisors from 1 to 4. Among powers of two every term from 8 on lacks 3, whereas 6 has divisors 1, 2 and 3. These earlier competitors exclude both endpoints and the exterior parameter ranges.

The restriction on the minimizing parameter set $S_n$ in A384669 remains a separate question. All arguments in this companion are analytic or elementary comparisons of integers. The machine-checked endpoint counterexample is documented separately.

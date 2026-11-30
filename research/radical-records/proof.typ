#set page(margin: (x: 21mm,y: 18mm))
#set text(size: 10.5pt)
#set par(justify: true)
#align(center)[#text(size: 17pt,weight: "bold")[Maximal order and prime support of records in A355432]]
#align(center)[30 November 2026 · OEIS A360589]
#v(5pt)
Let $f(n)$ count positive $k<n$ with the same radical as $n$ that do not divide $n$. A record exceeds every earlier value. For all records after the first two we prove every condition in De Vlieger’s 2024 conjecture except the claim that some prime divides the record to the first power. We also determine the sharp maximal order of $f$, the asymptotic number of distinct prime divisors of a record, and the logarithmic size of its radical.

*Reduction to smooth numbers.* Write $P$ for the prime support of $n$, $R="rad"(n)$ and $S=n/R$. Let $Psi_P(x)$ count positive integers at most $x$ with all prime factors in $P$. Then
$ f(n)=Psi_P(S)-tau(S). $
Every integer with radical $R$ is uniquely $R d$ with $d$ supported on $P$. It divides $n$ precisely when $d$ divides $S$. Including $d=S$ in both counts cancels it. Taking $n=6 dot 2^(B+3)$ gives more than $B$ witnesses, for example the $B+1$ cofactor nondivisors $3 dot 2^i$ with $0<=i<=B$. Thus there are infinitely many records. Their integer values increase strictly, so at the third and subsequent records $f(n)>=2$.

*Exact restrictions.* Whenever $f(n)>0$, $n$ is neither squarefree nor a prime power. In the squarefree case $S=1$. In the prime-power case all smaller numbers with the same support divide $n$. If any prime $p in P$ exceeds $S$, it divides $n$ only once, and deleting it does not change the set of smooth cofactor nondivisors up to $S$. Therefore $f(n/p)=f(n)$, excluding a record. In particular the second smallest prime factor of any noninitial record is at most $S$.

Let $q$ be the smallest prime missing from $P$. We show $q<S$ at every record with $f(n)>=2$. Otherwise every prime up to and including $S$ belongs to $P$: the endpoint cannot be a missing prime because $S$ divides $n$. If $S<=6$, the raw counts $S-tau(S)$ for $S=1,dots,6$ are $0,0,1,1,3,2$. Thus $S=5$ or 6, $15 divides R$, and $n>=75$. But $f(54)=4$, giving an earlier larger value.

For $S>=7$, Bertrand’s postulate gives a prime $S/2<p<S$ (apply it to $floor(S/2)$; an even endpoint $S>=8$ is composite). It belongs to $P$ and does not divide $S$. Put $Q=P without {p}$, $T=R/p$ and $m=2 T S<n$. Its radical is $T$, since $2 in Q$ and $S$ is supported on $Q$. Map each old cofactor witness $d$ to $2d$, except when $d=p$. For $d!=p$ we have $p ∤ d$ since $d<=S<2p$. Hence $2d$ is $Q$-smooth, is at most $2S$, and does not divide $2S$. Replace the remaining witness $p$ with an odd $u<=S$, distinct from $p$, that does not divide $S$. For $S=7$ use $u=3$. For $S>=8$ the largest two odd numbers strictly below $S$ both exceed $S/2$; use either one different from $p$. This odd number is $Q$-smooth and cannot divide $2S$. Its parity makes the map injective. Thus $f(m)>=f(n)$, proving the restriction.

The companion Lean reduction proves these statements from the registered definition, including the finite initial comparison, Bertrand step, injection, unboundedness and indexing of the records. The remaining clause is equivalent to excluding squareful records: $R^2 divides n$ exactly when every prime in $P$ has exponent at least two. The reduction leaves the two cases of initial and noninitial segments of primes.

#pagebreak()
*Maximal order.* Put $M(x)=max_(1<=n<=x) f(n)$, $L=log x$ and $U=L/log L$. As $x->infinity$,
$ log M(x) tilde (log 2)U. $
For the upper bound fix $0<epsilon<1$. Call primes up to $L^(1-epsilon)$ small. In any integer up to $x$, the exponents at those primes have at most $(1+L/log 2)^(floor(L^(1-epsilon)))=exp(o(U))$ combined possibilities. Suppose the support $P$ of $n<=x$ contains $r$ larger primes. For a cofactor witness with exponents $b_p$, the integer $R d$ has exponent $1+b_p$ at each of these primes and is at most $x$. Therefore $sum_(p " large")(1+b_p)<=N=floor(U/(1-epsilon))$. Stars and bars gives at most $binom(N,r)<=2^N$ vectors. Taking the limsup and letting $epsilon$ decrease to zero proves the sharp upper constant.

For the lower bound fix $delta>0$ small and take $r=floor((1-delta)U/2)$. Let $P$ be the first $r$ primes and $R$ their product. By the prime number theorem $log p_r tilde log L$, so $p_r^(2r)<=x^(1-delta/2)$ eventually. Choose $S$ to be the largest power of two at most $x/R$. Then $S>=x/(2R)>=p_r^r$. Every product of at most $r$ primes from $P$, counting multiplicity, is at most $S$ and gives a different integer for each exponent vector. Thus $Psi_P(S)>=binom(2r,r)$. The divisor penalty $tau(S)=O(L)$ is negligible. Stirling’s formula gives $log M(x)>=(1-delta+o(1))(log 2) U$. Let $delta$ decrease to zero.

*Shape of the records.* Along records $n->infinity$, with $L=log n$,
$ omega(n) tilde L/(2 log L), quad log "rad"(n) tilde L/2. $
Indeed $f(n)=M(n)$. For fixed $epsilon$, at most $L^(1-epsilon)=o(U)$ support primes are small. If $r$ is the number of larger support primes, the preceding upper bound gives $log M(n)<=o(U)+N H(r/N)$, where $H(s)=-s log s-(1-s)log(1-s)$. The entropy has its unique maximum $log 2$ at $1/2$. If $omega(n)/U$ had a subsequential limit different from $1/2$, passing to that subsequence and then letting $epsilon$ decrease to zero would contradict the lower bound. Boundedness of the quotients follows from $r<=N$.

The radical includes these $r$ primes, giving $log R>=(1-epsilon)r log L$. This implies the lower limit at least $1/2$ after division by $L$. If $log R>=(1/2+eta)L$ along a subsequence for some $eta>0$, every cofactor is at most $n/R$. The large-prime exponent vectors would then number at most
$ binom(r+floor((1/2-eta)U/(1-epsilon)),r). $
Choose $epsilon<2eta$. Since $r/U->1/2$, the top index is at most $(1-c)U$ for some $c>0$. Even the upper bound two to that power contradicts maximal order. This proves the radical limit.

*Finite verification.* For each dyadic interval the accompanying program starts with the previous record height. Among supports of a fixed size extending a given sorted list of primes, adding the smallest possible unused primes yields an upper bound for the entire branch: its radical is least and its smooth cofactor count is largest, by componentwise replacement in exponent vectors. A branch whose upper bound cannot exceed the record is discarded. For every surviving support the program enumerates its smooth cofactors in order, subtracts $tau(S)$ from their one-based ranks, and compares the resulting candidates globally. Through $2^80$ this exhaustively verifies all 78,829 records; the first 2,071 match #link("https://oeis.org/A360589/b360589.txt")[the published table] exactly. The largest record in that range is 1,208,804,212,384,677,013,625,520 with value 5,997,924. An independent integer sieve also reproduces all records up to one million. All noninitial records in that range have at least one prime of exponent one. The all-length assertion about that exponent remains open. The original conjecture appears in #link("https://oeis.org/A360589")[OEIS A360589].

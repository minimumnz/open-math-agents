#set page(margin: (x: 23mm,y: 20mm))
#set text(size: 11pt)
#set par(justify: true)
#align(center)[#text(size: 17pt,weight: "bold")[Divisibility of the $n$-th deeply composite number]]
#align(center)[30 November 2026]

For real $x$ put $sigma_x(m)=sum_(d divides m) d^x$. A positive integer $m$ is #emph[deeply composite] if, for all sufficiently negative real $x$, it satisfies $sigma_x(m)>sigma_x(b)$ for every positive $b<m$. Write $a(1),a(2),dots$ for these integers in increasing order and $L_k="lcm"(1,dots,k)$ with $L_0=1$. Hal M. Switkay proposed the following divisibility in September 2025. #link("https://oeis.org/A095848")[OEIS A095848].

*Theorem.* For every $n>=1$, the integer $a(n)$ is divisible by $L_(floor(sqrt(2n)))$.

*The first differing divisor.* For distinct positive $u,v$, let $d$ be the smallest positive integer dividing exactly one of them. Cancel the common terms in $sigma_(-t)(u)-sigma_(-t)(v)$ and divide by $d^(-t)$. All remaining terms other than the one from $d$ tend to zero as $t$ tends to infinity. The comparison for large $t$ therefore favors the owner of $d$. There are only finitely many predecessors of any fixed integer, so a common threshold suffices for all its comparisons. In particular $L_j$ is deeply composite: any smaller positive integer misses a divisor at most $j$, and $L_j$ contains them all. The $L_j$ are unbounded, so the sequence $a(n)$ exists for every index.

*Counting before a given lcm.* If a deep record $m$ satisfies $m>=L_j$, then $L_j$ divides $m$. Otherwise $L_j<m$ and the least missing divisor up to $j$ makes $L_j$ beat $m$ for all sufficiently negative exponents. For a given positive $m$, choose the largest $j$ with $L_j<=m$; this exists since $L_j>=j$ for $j>=1$. Thus a deep record in the interval $L_j<=m<L_(j+1)$ is a multiple of $L_j$. Because $L_(j+1)<= (j+1)L_j$, this interval contains at most $j$ such multiples. Empty intervals contribute zero.

Let $D(k)$ count deep records strictly below $L_k$. Each one occurs in a block indexed by some $j<k$, giving
$ 2D(k) <= 2 sum_(j=0)^(k-1) j = k(k-1). $
Now take $k=floor(sqrt(2n))$. If $a(n)<L_k$, its first $n$ records would give $n<=D(k)$, and hence $k^2<=2n<=k(k-1)$, impossible since $k>=1$. Therefore $a(n)>=L_k$, which proves the claimed divisibility.

*Sharper counting bound.* The ratio $L_u/L_(u-1)$ is 1 unless $u=p^e$ is a prime power, when it is $p$. Consequently
$ D(k) <= sum_(p^e<=k, e>=1) (p-1), $
where $p$ runs over primes. By partial summation and the prime number theorem, the terms with $e=1$ sum to $(1+o(1)) k^2/(2 log k)$. The terms with $e>=2$ are $O(k log k)$: there are at most $sqrt(k)$ possible bases, each at most $sqrt(k)$ and each appearing at most $log_2 k$ times. For any fixed $0<c<1$, substitution of $k=floor(c sqrt(n log n))$ gives $D(k)<n$ for all sufficiently large $n$. Thus $L_k$ also divides $a(n)$ in that range.

*Formal verification.* The accompanying Lean file proves the stated theorem for every index, the bound $2D(k)<=k(k-1)$, and the infinitude of the sequence. It imports the registered divisor-power definition in #link("https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a095849.lean")[the OMA A095849 statement]. The asymptotic refinement is a separate written corollary.

#set page(margin: (x: 20mm, y: 18mm))
#set text(size: 10.65pt)
#set par(justify: true)
#align(center)[#text(size:17pt,weight:"bold")[An exceptional-set bound for Erdős problem 681]]
#align(center)[30 November 2026]

Call $n>=1$ exceptional if no integer $i>=2$ makes $n+i$ composite with least prime factor $P^-(n+i)>i^2$. Kalogeropoulos’s OEIS A389680 conjectures that there are finitely many exceptional integers. The original Erdős question also allows $i=1$. A discussion on the Erdős Problems forum considers almost-all results for prime predecessors using rough numbers. We give a uniform quantitative bound directly for the version requiring $i>=2$. #link("https://oeis.org/A389680")[A389680] · #link("https://www.erdosproblems.com/681")[Erdős problem 681] · #link("https://www.erdosproblems.com/forum/thread/681")[Forum discussion].

*Theorem.* There is an absolute constant $C$ such that in any interval of $X$ consecutive positive integers, for all sufficiently large $X$, the number of exceptional integers is at most
$ C X exp(-sqrt(log X log log X)/200). $
The threshold and constant are independent of the interval’s position. With the Montgomery–Vaughan higher-moment theorem, the coefficient $1/200$ in the exceptional-set bound can be replaced by any fixed positive constant (page 3). In fact, put $H=floor(exp(sqrt(log X log log X)/100))$. Outside a set of size $O(X exp(-D/200))$, with $D=sqrt(log X log log X)$, every starting integer in the interval has at least $c H/log H$ distinct witnesses in $2<=i<=H+1$, for an absolute $c>0$. All logarithms are natural unless a base is displayed.

*The two cutoffs.* Put $y=(H+1)^2$, $z=y^2$ and let $C_w(n)$ count $i$ in $[2,H+1]$ for which $n+i$ has no prime factor at most $w$. For $n>=z$, every shift counted by $C_y(n)-C_z(n)$ has a prime factor at most $z<n+i$, and its least prime factor exceeds $y>=i^2$. Each such shift is a witness.

Write $delta_w=product_(p<=w)(1-1/p)$, the product being over primes. Mertens’s product theorem gives $delta_w tilde.op e^(-gamma)/log w$. In particular $delta_z/delta_y$ tends to $1/2$. The proof will show concentration of both counts near $H delta_w$. #link("https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf")[Rosser and Schoenfeld, formulas (3.25)–(3.26)].

*The complete-period second moment.* First take the starting residue uniformly modulo $Q=product_(p<=w)p$. The Chinese remainder theorem makes its residues modulo the individual primes independent. Write $delta=delta_w$. The mean of $C_w$ is $H delta$. For distinct shifts $i,j$ the probability both survive is
$ product_(p divides Q) (1-2/p+ bold(1)_(i equiv j mod p)/p)
  = sum_(r divides Q) b_r bold(1)_(i equiv j mod r), $
where $b_r=(product_(p divides r) 1/p)(product_(p divides (Q/r))(1-2/p))>=0$. For each fixed $i$, at most $floor((H-1)/r)$ other shifts in the block equal $i$ modulo $r$. Thus at most $H^2/r$ ordered distinct pairs belong to that congruence. Since
$ sum_(r divides Q) b_r/r = product_(p divides Q)(1-2/p+1/p^2) = delta^2, $
we have $bb(E)[C_w(C_w-1)] <= H^2 delta^2$ and $bb(E)[(C_w-H delta)^2] <= H delta$. This is the second-moment case of classical estimates for reduced residues. The argument above proves the bound we use. #link("https://annals.math.princeton.edu/1986/123-2/p04")[Montgomery and Vaughan, “On the distribution of reduced residues”].

#pagebreak()
*Transfer to an arbitrary interval.* Set $L=log X$ and $D=sqrt(L log L)$. Let $R$ be an even integer with $R=sqrt(L/log L)+O(1)$. Fix one shift, or two distinct shifts. For each prime $p<=w$, avoiding divisibility of the shifted integers forbids $nu_p<=2$ residue classes for the starting integer. For a squarefree product $d$ of these primes, the intersection of the bad conditions consists of $nu(d)=product_(p divides d)nu_p$ classes modulo $d$. Its probability in an interval of length $X$ differs from $nu(d)/d$ by at most $nu(d)/X$, regardless of the interval’s position.

Bonferroni’s inequalities bracket the probability of simultaneous survival between the inclusion–exclusion sums through orders $R-1$ and $R$. Each partial sum differs from its complete-period counterpart by at most
$ X^(-1) sum_(r=0)^R (2w)^r <= 2(2w)^R/X. $
The difference between the two complete-period bounds is at most
$ 1/(R!) (sum_(p<=w) nu_p/p)^R <= (e/R sum_(p<=w)2/p)^R. $
The multinomial expansion gives the first inequality. We use the classical bound $sum_(p<=w) 1/p=O(log log w)$, which also follows by taking logarithms of Mertens’s product formula.

For both cutoffs, $log(2w)<=(4/100+o(1))D$. Thus the logarithm of the first error is at most $-(0.96+o(1))L$. Since $log R=(1/2+o(1))log L$ and $log(sum_(p<=w)2/p)=O(log log L)$, the logarithm of the second is at most $-(1/2+o(1))D$. Their sum is at most $H^(-6)$ for all sufficiently large $X$. This controls every one-shift and two-shift probability, uniformly in the starting interval.

Averaging now over that interval, the first moment differs from the complete-period mean by at most $H H^(-6)$, and the second moment differs by at most $H^2 H^(-6)$, by expansion over ordered pairs including the diagonal. Hence
$ bb(E)_X[(C_w-H delta_w)^2] <= H delta_w + 3 H^(-4). $
By the second-moment inequality the proportion for which $abs(C_w-H delta_w)>H delta_y/10$ is $O(1/(H delta_y))=O(log H/H)$. Outside the union of the two exceptional sets, $C_y-C_z >= H(delta_y-delta_z)-H delta_y/5 >= H delta_y/5$ for large $X$. The interval contains at most $z$ values $n<z$. Finally $X log H/H+z=O(X exp(-D/200))$, proving the theorem.

*Consequences.* The exceptional set has upper Banach density zero, meaning that the supremum of its relative frequency over all intervals of length $X$ tends to zero. Its count through $X$ is smaller than $X/(log X)^A$ for every fixed $A>0$ and all sufficiently large $X$. The same estimate applies after restriction to prime predecessors $n=p-1$. A bound on the last exception would require further information. Moreover no fixed window of shifts suffices for every $n$: for each $H$, arbitrarily large multiples of $H!$ have $i divides n+i$ for every $2<=i<=H$.

#pagebreak()
*Arbitrarily large constants in the exponent.* Fix $A>0$. We claim that the uniform exceptional count is
$ O_A(X exp(-A sqrt(log X log log X))). $
Here $X$ tends to infinity with $A$ fixed. We use the higher-moment theorem of Montgomery and Vaughan. For fixed even $k$, for the primorial through $w$ and $w=(H+1)^2$ or $(H+1)^4$, it gives the complete-period bound
$ bb(E)[abs(C_w-H delta_w)^k] <= C_k H^(k/2)(log H)^(d_k) $
for constants $C_k,d_k$. In this application $1/delta_w <= H <= Q$ for large $H$. The displayed estimate allows logarithmic losses. #link("https://annals.math.princeton.edu/1986/123-2/p04")[Montgomery and Vaughan (1986)] · #link("https://hrj.episciences.org/168/pdf")[H. L. Montgomery, “The combinatorics of moment calculations”, §3, equation (16)].

Use $B=max(1,A)$, $c=1/(100(B+1))$, $H=floor(exp(c D))$ with $D=sqrt(L log L)$ and $L=log X$. Fix an even $k$ with $k c/2>2(B+1)$. The same Bonferroni comparison applies to any tuple of at most $k$ shifts, using $nu_p<=k$. Choose an even truncation order $R=(1/(10c)+o(1))sqrt(L/log L)$. The interval error is at most $2(k w)^R/X <= exp(-(0.6+o(1))L)$ at either cutoff. The complete-period truncation width is at most
$ (e/R sum_(p<=w) k/p)^R <= exp(-(1/(20c)+o(1))D). $
In particular the one- through $k$-shift probabilities differ between the interval and model by at most $epsilon=exp(-3(B+1)D)$, once $X$ is sufficiently large in terms of $A$. Repeated shifts cause no problem because their survival indicators are idempotent.

Expanding the centered $k$-th power, the absolute discrepancy of the two averaged moments is at most $(2H)^k epsilon$: for the $j$-th raw moment there are $H^j$ tuples, and the centering constant is at most $H$. Divide the resulting moment estimate by $(H delta_y/10)^k$ and use Markov’s inequality. For each cutoff, the exceptional proportion is at most
$ O_k(H^(-k/2)(log H)^(d_k+k)+epsilon (log H)^k) = O_A(exp(-A D)). $
As before, the remaining starts have many composite witnesses, and $z/X$ is negligible.

*The distribution of the least successful shift.* For every fixed $h$, the natural density of starts with no witness among $2,dots,h+1$ exists. Up to a density-zero set where one of the finitely many translates is prime, this event depends only on the starting residue modulo the product of the primes through $(h+1)^2$: success at $i$ means avoiding every prime at most $i^2$. Outside the same density-zero set, having no witness implies $C_((h+1)^2)=0$. The fixed even moment bound gives a tail $O_k(h^(-k/2)(log h)^(O_k(1)))$. Thus the least witness has a limiting probability law on finite integers and this law has finite moments of every order. Its support is unbounded: multiples of $lcm(2,dots,h+1)$ have positive density and witness none of those shifts. Its first three masses, at shifts 2, 3 and 4, are $1/3$, $8/35$ and $96/1001$. For shift 3, coprimality of $n+3$ to 210 already makes $n+2$ even. For shift 4, coprimality of $n+4$ to 30030 makes $n+3$ even; failure at 2 requires $3 divides n+2$, selecting exactly half the reduced classes. The companion enumerates the first 19 masses by exact inclusion–exclusion; the limiting probability of finding a witness by shift 20 is approximately 0.9816035950.

#pagebreak()
*The submitted reduction.* The Lean reduction uses the simpler scale $h=2^floor(sqrt(floor(log_2 n)))$, constant on each block $2^ell <= n < 2^(ell+1)$. Write $y'=(h+1)^2$, $z'=min(n,(y')^2)$, $t=h/(3 floor(log_2(h+1)))$ for large $n$. Count shifts with least prime factor exceeding the cutoff. Every failed starting integer satisfies at least one of
$ C_(y')(n)<=t, quad C_(z')(n)>t. $
Indeed the existence of any shift counted at the lower cutoff and excluded at the upper cutoff would give a witness. At an exceptional start the lower count is therefore at most the upper count, which proves the disjunction. The two submitted hypotheses require witnesses only on these respective sets of starts.

Each set is sparse. On the block $[X,2X)$ with $X=2^ell$, we have $log h=(sqrt(log 2)+o(1))sqrt(log X)$, $z'=(h+1)^4$ for large $X$, and the same Bonferroni argument gives an error at most $h^(-6)$ per survival probability. Mertens’s formula puts the two mean counts on the scale $h/log h$, with respective leading constants $e^(-gamma)/2$ and $e^(-gamma)/4$. The threshold’s leading constant $(log 2)/3$ lies strictly between them. Hence each tail occupies $O(log h/h)$ of its block. Finiteness on those remaining starts is open.

*Exact enumeration.* A composite $m$ with least prime factor $p$ supplies witnesses for precisely the integers in the interval $[m-floor(sqrt(p-1)),m-2]$, interpreted as empty when the left endpoint exceeds the right. This gives an exact segmented sieve: visit $m$ in decreasing order and keep the smallest left endpoint of a nonempty interval seen. Upon processing $m=n+2$, all processed right endpoints are at least $n$. Thus $n$ has a witness exactly when the smallest left endpoint is at most $n$. For $n<=X$ only offsets with $i^4<n+i$ can work, since $P^-(n+i)<=sqrt(n+i)$ for composites. This supplies an exact finite upper endpoint.
#align(center)[#table(columns: 3, inset: 3pt, stroke: 0.4pt,
  [Search limit], [Exceptional starts], [Last exceptional start],
  [$10^6$], [257,940], [999,968],
  [$10^8$], [6,618,149], [99,999,960],
  [$10^9$], [23,132,390], [999,999,522],
  [$10^10$], [56,158,293], [9,999,997,597],
  [$10^11$], [89,527,276], [99,999,974,182],
)]

*Verification.* The Lean companion proves the ordered-pair bound, the product expansion and the resulting factorial-moment estimate from the Chinese-remainder joint probabilities. It also verifies the witness test, the factorial example and both endpoint facts used by the census. A separate implementation tested all counts through $10^5$ and the last exception at each larger tabulated cutoff. The manuscript supplies the inclusion–exclusion transfer and the limiting estimates using Mertens’s theorem. The project checker separately accepted the reduction to the two sieve tails. The code and exact census accompany the manuscript.

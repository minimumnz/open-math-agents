#set document(title:"Small fibers of the subpartition count")
#set page(paper:"a4",margin:(x:21mm,y:20mm),numbering:"1")
#set text(size:11pt)
#set par(justify:true)
#align(center)[#text(size:17pt,weight:"bold")[Small fibers of the subpartition count]]
#align(center)[A quantitative almost-all theorem for OEIS A116473 · November 2026]

Let $A(n)$ be the number of Young diagrams with exactly $n$ subdiagrams, including the empty subdiagram. Franklin T. Adams-Watters conjectured in 2006 that $A(n)$ tends to infinity. We prove that for every $B,H>0$,
$ #sym.hash {n<=X: A(n)<=B log log n} = O_(B,H) (X/(log X)^H), $
with the count starting at $n=3$. Thus even the inputs with at most $B log log n$ witnesses are sparse to every fixed logarithmic order. This does not settle pointwise divergence.

*Counting a three-parameter family.* For $a>=b>=1$, $t>=1$, take the partition $lambda=(a,b,1^(t-1))$. Its tail $(b,1^(t-1))$ has one empty subdiagram and exactly $t$ nonempty subdiagrams of each width $j=1,dots,b$. For each such subdiagram the new first row can have any length from $j$ to $a$. Thus its full number of subdiagrams is
$ N(a,b,t)=(a+1)(1+t b)-t b(b+1)/2. $
In particular $N(a,b,t)=n$ is equivalent to
$ (t b+1)(t(2a-b+1)+1)=2t n-t+1. $
For example, exactly $tau(4n-1)/2-1$ diagrams of shape $(a,b,1)$ have $n$ subdiagrams: $4n-1$ is 3 modulo 4, and any factor pair $1<m<m'$ gives $b=(m-1)/2$, $a=(b+(m'-1)/2-1)/2$, with $a>=b$. Here $tau$ is the divisor-counting function.

Fix $J$. For primes $p>2J+2$ and $1<=t<=J$ with $p equiv 1 mod t$, mark the one residue
$ 2t n equiv t-1 mod p. $
At a fixed prime the residues for distinct $t$ are distinct by cross-multiplication. A marked $n$ with $p<=sqrt(n)/2$ yields a diagram above: put $b=(p-1)/t$ and $a=(n+t b(b+1)/2)/p-1$. The congruence makes $a$ integral since $p$ is odd. The bound on $p$ ensures $n>=p(b+1)$, so $a>=b$. Distinct marked primes produce distinct diagrams because the tail has exactly $p$ subdiagrams. If $rho(p)$ counts the marked residue classes, then
$ rho(p)=sum_(1<=t<=J) [p equiv 1 mod t], quad
sum_(p<=z) rho(p)/p=kappa_J log log z+O_J(1), quad
kappa_J=sum_(t=1)^J 1/phi(t). $
We omit the finitely many small primes throughout. The last equality is Mertens's theorem in each fixed arithmetic progression, including $t=1$. In particular $kappa_J>=sum_(t<=J)1/t$ tends to infinity.

*The exceptional set.* Work on $X<=n<2X$ and set $z=exp(sqrt(log X))$. For large $X$ each marked prime $p<=z$ supplies a diagram. Write $nu(n)$ for their number. We bound the mean of $2^(-nu(n))$, the probability that no marked prime survives if each prime is selected independently with probability $1/2$. Truncate inclusion–exclusion at even order $r$, where $r$ is the least even integer at least $C log log X$. Bonferroni gives an upper bound. For a squarefree product $d$ of $j<=r$ primes its averaged contribution is
$ 2^(-j) ( product_(p divides d) rho(p)/p + O(X^(-1) product_(p divides d) rho(p)) ). $
This follows directly from the Chinese remainder theorem, with at most one unit of counting error per residue. The total error from replacing these counts by densities is $O((r+1)(J z)^r/X)=X^(-1+o(1))$.

For the independent residue model the untruncated expectation is $product_(p<=z)(1-rho(p)/(2p))$. Even and odd Bonferroni bounds differ by at most $mu^(r+1)/(r+1)!$, where $mu=sum_(p<=z)rho(p)/(2p)=O_J(log log X)$. Choosing $C$ sufficiently large for $J,H,B$ makes this error smaller than any prescribed inverse power of $log X$, by $(r+1)!>=((r+1)/e)^(r+1)$. Finally $log log z=(log log X)/2$, so the product is $O_J((log X)^(-kappa_J/4))$. On the exceptional set $nu(n)<=B log log (2X)$, hence Markov's inequality costs a factor at most $(log (2X))^(B log 2)$. Choose $J$ with $kappa_J/4>H+B log 2+1$. This proves the asserted bound on a dyadic interval. Summing the intervals above $sqrt(X)$ changes the constant only, and the inputs below $sqrt(X)$ are absorbed by the same bound.

#text(size:9pt)[Problem and original conjecture: #link("https://oeis.org/A116473")[OEIS A116473]. The classical Mertens theorem in arithmetic progressions used here is for fixed modulus only. All factors, shapes, and truncations used in the argument are explicit.]

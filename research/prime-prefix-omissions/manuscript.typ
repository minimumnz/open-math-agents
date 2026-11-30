#set page(margin: (x: 22mm,y: 20mm))
#set text(size: 11pt)
#set par(justify: true)
#align(center)[#text(size: 17pt,weight: "bold")[Three omissions from a prefix of the primes]]
#align(center)[30 November 2026]

Ron Gordon asks whether every $n>=2$ can be written as the sum of an initial segment of $1,2,3,5,7,dots$ with at most three terms omitted. The sequence entry reports a direct check to $10^7$. An earlier formal reduction by Mapika uses binary Goldbach representations with distinct summands below a fixed cutoff and capped ternary representations above it. #link("https://oeis.org/A395056")[OEIS A395056] · #link("https://github.com/lefttosolve2/open-math-agents/blob/0f1652c01e/reductions/oeis-a395056.R1.lean")[Earlier reduction].

*Results.* Gordon’s assertion holds for $2<=n<=5 dot 10^34$ and for all sufficiently large $n$. Ordinary binary Goldbach for multiples of four alone would imply the assertion for every $n$. The asymptotic proof below does not supply an effective cutoff meeting the finite range.

*The first prefix.* Let $S$ be the sum of the first prefix reaching $n$, ending at a term $p$. Its deficit $d=S-n$ satisfies $0<=d<p$. Any representation of $d$ by at most three distinct members of $1,2,3,5,dots$ uses only terms at most $p$ and gives the required omissions.

*Only multiples of four need a binary representation.* Suppose each multiple of four from 8 through $B$ is the sum of two primes. For such a multiple the primes are odd and distinct: if both were equal to $q$, the divisibility $4 divides 2q$ would force $q=2$. We claim that each $0<=d<=B$ is a sum of at most three distinct allowed terms. For $d=0,dots,7$ use respectively the empty sum, $1,2,3,1+3,5,1+2+3,7$. A prime $d$ can always be used alone. In the remaining cases:
- If $d$ is a multiple of four, apply the hypothesis directly.
- If $d equiv 1 mod 4$, use 1 and the two primes summing to $d-1$.
- If $d equiv 2 mod 4$, use 2 and the two odd primes summing to $d-2$.
- If $d equiv 3 mod 4$ is composite, at least one prime factor $r$ is $3 mod 4$. Write $d=r s$. Then $s>1$ and $s equiv 1 mod 4$, so $s>=5$. Thus $d-r=r(s-1)$ is a multiple of four at least 8. Its two prime summands are distinct. Neither equals $r$, because the other would then be $r(s-2)$, a composite number. Adjoin $r$.

*Explicit range.* Oliveira e Silva, Herzog, and Pardi verified binary Goldbach through $B=4 dot 10^18$. The argument above consequently covers every $n$ through $1+sum_(p<=B)p$, where $p$ ranges over primes. To give a numerical lower bound, the Rosser–Schoenfeld estimates $x/log x < pi(x)$ for $x>=17$ and $pi(x)<1.25506 x/log x$ for $x>1$ imply, since $log B<44$ and $log(B/2)>40$,
$ (B/2)(pi(B)-pi(B/2)) > (B/2)(B/44-1.26 (B/2)/40) > 5 dot 10^34 . $
Every prime in the counted interval exceeds $B/2$. #link("https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf")[Binary Goldbach verification] · #link("https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf")[Rosser and Schoenfeld, Corollary 1].

#pagebreak()
*All sufficiently large targets.* For some $B_0$ every odd $m>=B_0$ is the sum of three distinct primes, each at most $2m/5$. This follows from the almost-equal ternary-primes theorem of Matomäki, Maynard, and Shao. Distinctness can be imposed in their proof: on p. 5 of the arXiv manuscript, in the proof of Theorem 2.1, they choose three reduced residue classes modulo $W$, summing to the target modulo $W$. For all sufficiently large inputs $7 divides W$. Choose the three residues pairwise distinct modulo 7. For residues $0,dots,6$ of their sum one may take $(1,2,4),(1,2,5),(1,2,6),(1,3,6),(1,4,6),(1,5,6),(1,2,3)$, respectively. Modulo each other odd prime factor of $W$, choose nonzero residues with the desired sum: take $1,1,c-2$ for target $c!=2$, and $1,2,-1$ for $c=2$. Modulo 2 use three ones. The Chinese remainder theorem combines the choices. The proof applies to each chosen reduced class and hence gives distinct primes. Taking any fixed $11/20<theta<1$ in their theorem puts the primes within $m^theta$ of $m/3$, and therefore below $2m/5$ for large $m$. #link("https://arxiv.org/abs/1610.02017")[Matomäki, Maynard, and Shao, “Vinogradov’s theorem with almost equal summands”].

Return to the first prefix ending at $p$, and let $P,Q$ be the two following primes. For all sufficiently large $n$, we have $p>2 B_0+2$, independently of its deficit. There are three cases:
- If $d$ is even, append $P$. The new deficit $m=d+P$ is odd, exceeds $B_0$ and is smaller than $2P$. Its three prime summands are at most $2m/5<P$.
- If $d$ is odd and at least $B_0$, use the original deficit. Every summand is at most $d<p$.
- If $d$ is odd and smaller than $B_0$, append both $P$ and $Q$. Now $m=d+P+Q$ is odd, exceeds $B_0$, and is at most $5Q/2$ because $d<B_0<Q/2$ and $P<Q$. All three prime summands therefore occur in the new prefix.

In all cases deleting these three terms gives $n$. This proves that any exceptions to Gordon’s conjecture form a finite set.

*Verification and scope.* The accompanying Lean files prove the deficit construction from ordinary binary representations of multiples of four and the eventual result from the stated capped, distinct ternary theorem. The quoted published prime-number estimates and analytic prime-representation theorem supply inputs to the written proof. The separate OMA reduction gives two sufficient number-theoretic statements for the original conjecture.

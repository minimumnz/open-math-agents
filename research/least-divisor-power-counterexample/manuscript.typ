#set page(margin: (x: 21mm,y: 17mm))
#set text(size: 10.5pt)
#set par(justify: true)
#align(center)[#text(size: 17pt, weight: "bold")[The least counterexample to a union of divisor-power records]]
#align(center)[30 November 2026]

Let $sigma_x(n)=sum_(d divides n)d^x$, where $n$ is a positive integer. A strict record at $x$ exceeds the value at every smaller positive integer. The highly composite numbers are the strict records at zero. The deeply composite numbers are strict records at every sufficiently negative real exponent. After giving a counterexample at $x=-1$ to his proposed union of these two classes, Hal M. Switkay asked for the least counterexample allowing any $x<0$. A previous Lean proof verified a counterexample at $N=32 125 373 280$ using $x=-4$. The question here is its minimality over all negative real exponents. #link("https://oeis.org/A396596")[OEIS A396596] · #link("https://www.trureturing.org/research/oeis-a396596-divisor-power-union/")[Prior formal counterexample].

*Theorem.* $N=32 125 373 280$ is the least positive integer outside both classes that is a strict divisor-power record at some negative real exponent. It is a record already at $x=-2$.

*Canonical integers.* Write $x=-t$ with $t>0$. Move all prime exponents onto the initial segment of the primes and arrange them in nonincreasing order. This preserves divisor count, decreases the integer strictly unless it already has this form, and weakly increases every $sigma_(-t)$. For a swap of exponents $a<b$ at primes $p<q$, a divisor with $q$-exponent at most $a$ is unchanged. For all other divisors interchange the exponents of $p$ and $q$. This gives a bijection to the new divisors and each image is at most its preimage. Replacing a prime with a smaller unused prime has the same properties. Thus every record in question is canonical, and testing the earlier canonical integers suffices.

The verifier visits every ordered exponent vector whose product is at most $N$. It tries every positive exponent up to the preceding exponent, stopping as soon as the product exceeds $N$. The first exponent is bounded by the binary length of $N$. This yields 2,423 integers, including 1 and $N$.

*The record at $N$.* Compute $sigma_(-2)(n)$ exactly as the product over $p^a || n$ of $sum_(j=0)^a 1/p^(2j)$. The largest value on earlier canonical integers occurs at $M=27 935 107 200$, and
$ sigma_(-2)(N)-sigma_(-2)(M) = 959310258175/4818112083937152 > 0. $
Both integers have 3,072 divisors, which excludes $N$ at zero. The earlier integer $26 771 144 400$ owns 25, the least positive integer that divides exactly one of it and $N$. As $t$ tends to infinity, the term $25^(-t)$ eventually exceeds the absolute sum of all larger differing terms. This excludes $N$ for all sufficiently large $t$.

*Ruling out smaller counterexamples.* Scan the earlier canonical integers in increasing order. The maximum divisor count to date determines record status at zero. The deep order is lexicographic on divisor membership starting at 1. Indeed the smallest differing divisor determines the eventual sign as above. For two prime exponent vectors $a_p,b_p$, that divisor is the least $p^(1+min(a_p,b_p))$ over differing coordinates. Keeping the greatest vector to date in this order determines all the deep records among the canonical integers and hence among all positive integers. Either endpoint condition suffices to exclude a counterexample. The remaining cases have a smaller witness whose sum is at least as large for each $t>0$.

#align(center)[#table(columns: (1fr,auto),align: (left,right),stroke: 0.4pt,inset: 4pt,
[Certificate for an earlier canonical integer],[Count],
[Highly composite or deeply composite],[91],
[One earlier witness by sorted prime powers],[2,315],
[One earlier witness by a polynomial inequality],[13],
[Two earlier witnesses on complementary exponent intervals],[3],
[Total],[2,422])]

#pagebreak()
*Sorted prime-power certificate.* Let $a_p$ be the exponents of the proposed earlier witness and $b_p$ those of the integer under test. Discard coordinates with $a_p=b_p$. Put $A_p=p^(a_p+1)$ and $B_p=p^(b_p+1)$. By geometric summation and cancellation of the identical denominators, the sign of the desired comparison is that of
$ product_p (1-A_p^(-t))-product_p (1-B_p^(-t)). $
Let $u_i=log log A_i$ and $v_i=log log B_i$, sorted separately in increasing order. It suffices to have $sum_(i<=h) u_i >= sum_(i<=h) v_i$ at every prefix. Indeed $g(u)=log(1-exp(-t e^u))$ has positive decreasing derivative $w/(e^w-1)$, with $w=t e^u$. Concavity gives $g(u_i)-g(v_i)>=g'(u_i)(u_i-v_i)$. Summing by parts expands the right side as a nonnegative linear combination of the prefix differences. Exponentiating proves weak domination for all $t>0$, which rules out a strict record.

A prefix comparison amounts to comparing products of $(a_p+1)log p$ and $(b_p+1)log p$. If the underlying primes agree, their logarithms cancel. Otherwise enclose each $4096 log_2 p$ by the binary lengths of $p^4096$ and $p^4096-1$, subtracting one from the former to get the lower bound. Sorting uses exact integer prime powers. Using the lower bounds for the witness and the upper bounds for its competitor suffices.

*Polynomial certificates.* Cancel the identical prime factors of the two Euler products, expand the remaining products into sums over divisors, and cancel equal divisors. For a positive integer scale $K$, set $z=2^(-t/K)$, so each surviving divisor contributes $plus.minus z^(K log_2 d)$. Round the exponent of each positive term up and the exponent of each negative term down. This gives a polynomial lower bound for the difference, since $0<z<1$. The necessary floors and ceilings are computed from integer binary lengths. Remove an initial power of $z$, which preserves the sign.

To prove $P(w)>0$ on $(0,1)$, the checker substitutes $w=1/(1+y)$ and multiplies by $(1+y)^D$, where $D=deg P$. If $P(w)=sum_j c_j w^j$, the coefficient of $y^i$ is $sum_j c_j binom(D-j,i)$, interpreting out-of-range binomial coefficients as zero. All coefficients must be nonnegative and at least one must be positive.

For each of the final three candidates the earlier witness changes at the rational value $r$ below. For $z>r$ the checker uses $z=1-(1-r)w$ and for $z<r$ it uses $z=r w$. Each substitution carries the respective open interval to $0<w<1$. At $z=r$ it verifies a strict inequality directly by exact integer evaluation.

#align(center)[#table(columns: (auto,auto,auto,auto,auto),align: right,stroke: 0.4pt,inset: 4pt,
[Candidate],[Witness for $z>r$],[Witness for $z<r$],[$K$],[$r$],
[49,008,960],[43,243,200],[36,756,720],[48],[9857/10000],
[931,170,240],[735,134,400],[698,377,680],[12],[9303/10000],
[21,416,915,520],[13,967,553,600],[16,062,686,640],[6],[7937/10000])]

All 2,422 smaller canonical integers are thereby accounted for, and the divisor bijections cover the noncanonical integers. The result follows.

*Reproduction.* Run #raw("python3 verify.py"). The standalone program contains all witnesses, discovers the prefix certificates by finite search, and checks every comparison using integer and rational arithmetic. It needs no tables or network access.

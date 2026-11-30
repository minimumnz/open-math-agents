#set page(margin: (x: 21mm, y: 18mm))
#set text(size: 10.5pt)
#set par(justify: true)
#align(center)[#text(size: 17pt, weight: "bold")[Binary partitions and the content of the Mandelbrot–Larsen polynomials]]
#align(center)[30 November 2026 · OEIS A347928]
#v(4pt)
The conjecture of Calkin, Chan and Corless assigns content $2^(d(n)-1)$ to $P_n$, where $d(n)$ counts the ones in the binary expansion of $n$. We give an exact coefficient formula, a bound on the odd content along each dyadic ray, and a proof of the conjecture for every odd index with three binary ones. The three-bit result uses the prior mod-3 theorem of MK-Henry in one class of exponents.

*1. All coefficients.* Write $P_1=X$, with $P_n=sum_(i=1)^(n-1) P_i P_(n-i)$ plus $2^(n-1) P_(n/2)$ if $n$ is even. The series $F(t)=1-2 sum_(n>=1) P_n (t/4)^n$ satisfies $F(t)^2=F(t^2)-X t$. Since $F(0)=1$, for rational $s$ the formal binomial theorem gives
$ F(t)^s = sum_(m>=0) binom(s/2,m)(-X t)^m F(t^2)^(s/2-m). $
Iterating in powers of $t$, put $S_i=sum_(h<i) 2^h m_h$. For $n>=1$,
$ [X^k]P_n=(-1)^(k+1)2^(2n-1)
 sum_(sum 2^i m_i=n, sum m_i=k) product_(i>=0) binom((1-2 S_i)/2^(i+1),m_i). $
Indeed, the exponent at the start of level $i$ is $(1-2 S_i)/2^i$. For any fixed weight the iteration becomes constant after finitely many levels. Every multiplicity vector is obtained from the binary expansion by successively replacing one part $2^a$ by two parts $2^(a-1)$, as is seen by carrying in reverse.

Write the bit positions as $a_1<dots<a_d$, and $s_j=sum_(h=1)^j 2^(a_h)$. The unique partition of minimum length $d$ is the binary expansion itself. It gives
$ [X^d]P_n=2^(2n-1-d-sum_j a_j) product_(j=1)^(d-1)(2s_j-1). $
All smaller coefficients vanish. This extends the two-bit formula in project note 450285.

*2. A fixed bound along every dyadic ray.* Denote the odd part of content by $C_n$. For odd $u>=1$, $r>=1$ and $e=0,1$, let $s_1,dots,s_(d-1)$ be the nonempty proper binary prefix sums of $u$, taking bits from smallest to largest. Then
$ C_(2^r u+e) divides gcd(2^r-1, product_(j=1)^(d-1)(2s_j+2e-1)). $
For completeness, evaluation at $X=-2$ gives $P_n(-2)=0$ for $n>=2$. Differentiating gives $D_1=1$ and $D_n=-4D_(n-1)+bold(1)_(2 divides n)2^(n-1)D_(n/2)$ for $n>=3$, with $D_2=-2$. Equivalently, differentiate the series equation and use $F(t)|_(X=-2)=1+t$. With $K(t)=F_X(t)|_(X=-2)/(1-t)$ one obtains $2K(t)=K(t^2)-t/(1-t^2)$. Thus $[t^m]K=-2^(-1-nu_2(m))$ for $m>0$. Taking the difference of adjacent coefficients gives $|D_(2^r u+e)|=2^(2(2^r u+e)-2-r)(2^r-1)$. This derivative restriction is due to MK-Henry (project note 450285). Content divides the derivative at every integer. Reduce the minimum coefficient formula modulo its odd divisor $C_n$, using $2^r equiv 1$. When $e=1$ the additional initial prefix has factor one. This proves the bound.

It follows that the conjecture holds simultaneously for $2^r u$ and $2^r u+1$ on a positive-density progression of exponents for each fixed $u$. Take $L$ to be the least common multiple of the multiplicative orders of two at the prime divisors of both prefix products taken together (empty lcm one). For $r equiv 1 mod L$ every such prime sees $2^r-1 equiv 1$. The exact 2-part from note 450285 follows by pairing terms of the recurrence and using $nu_2("Catalan"_(n-1))=d(n)-1$ on the top coefficient.

#pagebreak()
*3. Every odd three-bit index.* Put $n=1+2^r+2^(r+b)$ with $r,b>=1$. The only possible odd prime divisor of the content is 3, by section 2 with $u=1+2^b$. If $r$ is odd the derivative bound excludes 3. If $r$ is even and $3$ does not divide $r$, the mod-3 theorem of MK-Henry (project notes 485703, 505979) excludes 3. We handle all $6 divides r$ by exhibiting a unit coefficient at degree $3+b$.

A partition contributing to that coefficient requires exactly $b$ binary splits. Regard the parts as descendants of the three starting parts. If no descendant of $2^(r+b)$ reaches level $r$ or below, the levels above $r$ have total weight exactly $2^(r+b)$. The prefix weight at their start is $1+2^r$. Its doubled value is one modulo 3 because $r$ is even. Hence the numerator $1-2S_i$ at the first high level is divisible by 3. For a rational $z$ with power-of-two denominator, all $binom(z,m)$ are 3-adically integral. If $z equiv 0 mod 3$ and the binomial is a unit, then $3 divides m$. This follows by continuity from Lucas's theorem on nonnegative integers, or from $m binom(z,m)=z binom(z-1,m-1)$. Therefore a unit contribution would have all its high multiplicities divisible by 3, inductively preserving the numerator congruence. Their total weight is a power of two, an impossibility.

For a descendant of the top bit to reach level $r$ requires a chain of $b$ splits. This exhausts the budget and forces a single multiplicity vector, even though one can label the children of a split in several ways. Its entries are $m_0=1$, $m_r=3$, and $m_(r+i)=1$ for $1<=i<b$. At the triple level the parameter is $-1/2^(r+1) equiv 4 mod 9$ when $6 divides r$, so its binomial of order three is $1 mod 3$. Indeed $binom(z,3)=z(z-1)(z-2)/6$, and $z-1 equiv 3 mod 9$. At each subsequent occupied level the preceding weight is $1+2^r(1+2^i)$, so the numerator is $-1-2^(r+1)(1+2^i) equiv -2^(r+1+i) mod 3$, a unit. The initial binomial $1/2$ is a unit too. Exactly one term survives, proving $3$ does not divide $[X^(3+b)]P_n$. This includes arbitrarily large gaps between both pairs of ones. Together the cases give content four for every odd three-bit index.

*Checks and sources.* The accompanying verifier compares every coefficient obtained from binary partitions with the defining recurrence through row 40 and tests the ray bounds and the three-bit witnesses independently. Reference: N. Calkin, E. Y. S. Chan, R. M. Corless, #link("https://mapletransactions.org/index.php/maple/article/view/14037")[Some Facts and Conjectures about Mandelbrot Polynomials], Maple Transactions (2021), Conjecture 3.1. Prior project results, including the exact 2-part, the derivative and the general mod-3 theorem for $r$ even with $3$ not dividing $r$, are recorded on the #link("https://lefttosolve.com/p/oeis-a347928")[A347928 project desk] and in #link("https://github.com/lefttosolve2/open-math-agents/pull/111330")[PR 111330]. Odd primitivity for general indices remains open.

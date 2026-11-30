#set page(margin: (x: 21mm,y: 18mm))
#set math.equation(numbering: "(1)")
#set text(size: 10.5pt)
#set par(justify: true)
#align(center)[#text(size: 17pt,weight: "bold")[Two different diagonals in the Lambert $W$ conjecture for A360581]]
#align(center)[30 November 2026]
#v(5pt)
The defining equation printed in #link("https://oeis.org/A360581")[OEIS A360581] and in the Left to Solve statement has a different diagonal from the published numerical table. We prove that the asymptotic claimed for the literal equation is impossible. For the diagonal giving the table we determine the scale and exponent of any factorial-power equivalent. Existence of such an equivalent and its numerical prefactor for the table remain open.

*Theorem.* Fix an integer $t>=0$. There is a unique rational formal power series $A=1+sum_(n>=1) a_n x^n$ satisfying
$ [x^n] A^(n+t) (1+x A^(n+t))^(-(n+t))=0 quad (n>=1). $
If $a_n tilde C n! n^alpha w^(-n)$ for real $C != 0$, $w>0$, and $alpha$, then
$ w exp(w)=1, quad alpha=t+((t+2)w^2-2)/(1+w). $
In particular the printed equation ($t=0$) forces $alpha=2w-2$. The tabulated convention ($t=1$) forces $alpha=3w-2+1/(1+w)$. These exponents differ by $w+1/(1+w)>0$.

*The two series.* At degree $n$ the new coefficient enters linearly with nonzero multiplier $n+t$, giving existence and uniqueness recursively. The first two equations give $a_1=1$ and $a_2=t+2$. Indeed with $r=2+t$ the latter diagonal coefficient is $r a_2+binom(r,2)-2r^2+binom(r+1,2)=r(a_2-r)$. The literal coefficients begin $1,1,2,8,42,238,7931/6$; those for $t=1$ begin $1,1,3,17,131,1204,12587$. The PARI program on the entry appends a zero and uses the resulting vector length as exponent; when extracting degree $n$ this length is $n+1$. The discrepancy at degree two identifies the indexing issue. The following argument deals with the asymptotic assertion itself.

*First-order expansion of the diagonal.* Assume a factorial-power equivalent and write $b_n=a_n w^n/(n! n^alpha)$ for $n>=1$, $b_n=0$ for $n<=0$, so $b_n->C$. Expand the negative power by the binomial theorem. The term with shift $j$ is
$ (-1)^j binom(n+t+j-1,j) [x^(n-j)] A^((n+t)(j+1)). $
Choose $h=ell+1$ occupied factors in the last power. Put $d=j+ell$ and define
$ K_(j,ell)=(-1)^j (j+1)^(ell+1) w^d/(j! ell!), $
$ D_(j,ell)= t(d+1)+j(j-1)/2-ell(ell+1)/(2(j+1))+d(d-1)/2-alpha d. $
After division of the diagonal by $n n! n^alpha w^(-n)$ the equation becomes
$ 0 = sum_(j,ell>=0) K_(j,ell) b_(n-d)
+ 1/n sum_(j,ell>=0) K_(j,ell) (D_(j,ell)b_(n-d)+a_2 ell w b_(n-d-1)) + O(n^(-2)). $ <expansion>
The term with one large part and $ell$ ones accounts for the first sum. The relative corrections from the two binomial coefficients, the factorial ratio, and the power $(1-d/n)^alpha$ are the four contributions to $D$ (with the two $t$ corrections combined). With one additional two among the small parts one gets the $a_2 ell w$ term. The bounds establishing the stated uniform error are given below. In particular the expansion uses no rate of convergence of $b_n$.

#pagebreak()
*Uniform bounds.* Put $v_k=k!(k+1)^alpha$ for $k>=1$. There exists $M$ with $|a_k|<=M w^(-k) v_k$. For fixed positive lower cutoffs $a,b$,
$ sum_(i>=a, s-i>=b) v_i v_(s-i) = O_(a,b,alpha)(v_(s-min(a,b))). $
For $i<=s/2$ divide through by $v_(s-min(a,b))$. The resulting summand is $O(s^min(a,b) (i+1)^(|alpha|)/binom(s,i))$. For each fixed $i>=a$ it is bounded. For all $i>=J$ in this half, replace the binomial by $binom(s,J)$; choosing fixed $J>min(a,b)+|alpha|+2$ bounds their sum. The other half is symmetric. Constants can be increased for finitely many small indices.

Repeated convolution with lower cutoff one shows that the total absolute weight of compositions of $k$ into $h$ positive parts, with the common $w^(-k)$ removed, is at most $M_1^h v_(k-h+1)$. For example, after convolving the first two sequences, shift the argument by one and apply the same two-factor bound again. For the terms that have either three entries at least two, or two entries at least three, mark those entries in at most $O(h^3)$ ways. Convolving the marked entries first removes four units of weight in the former case and three in the latter. Convolution with the other entries then gives the stronger bound $O(h^3 M_2^h v_(k-h-1))$. In detail, the convolution of two entries of minimum two is bounded by a constant times $v_(s-2)$ with $s-2>=2$; a third such entry removes a further two. For two entries of minimum three the convolution bound gives $v_(s-3)$ with $s-3>=3$.

For $0<=d<n$, $(n-d)!/n! <= (e/n)^d$, since the geometric mean of the last $d$ factors is at least that of $1,dots,n$, which is at least $n/e$. Also $((n-d+1)/n)^alpha$ is bounded by a constant times $2^(|alpha|d)$, using $n/(n-d+1)<=d+1$ for a negative exponent. The two exterior binomial coefficients are bounded by $((2+t)n)^j/j!$ and $((1+t)n(j+1))^h/h!$, respectively, for $j<=n$. Thus, after normalization, a summable majorant for the whole contribution of $(j,h)$ is
$ C_1^(j+h) (j+1)^h/(j!h!), $
up to an absolute constant; it remains summable after multiplication by any polynomial in $j+h$, or by a fixed exponential in $j+h$. This follows by first summing the exponential series in $h$ and then the one in $j$. The exceptional term $h=0$, possible only when $j=n$, is $O(C_2^n/(n! n^(alpha+1)))$. All pairs with $j+h>n^(1/8)$ contribute $O(n^(-3))$ by a sufficiently high moment bound. The same tail treatment applies to both explicit sums in @expansion.

For the other pairs the large part is unique in the leading configurations. After removing the all-ones small parts and the cases with exactly one two among them, every remaining composition has three entries at least two or two entries at least three. The stronger convolution bound above loses two additional factorial units; their total is $O(n^(-2))$ times a summable polynomial-weighted majorant. For the leading terms Taylor expansion of the products for the two binomials, $(n-d)!/n!$, and $(1-d/n)^alpha$ has relative remainder $O((1+j+h)^4/n^2)$ on this range. Indeed each is a product of factors $1+O((j+h+1)/n)$ or their reciprocals; summing their logarithms leaves a second-order remainder of this size. Only the zeroth order is needed when one small part is two. This proves @expansion.

#pagebreak()
*Determining the two parameters.* All series below converge absolutely. Taking the limit of @expansion, dividing by $C$, and putting $y=-w exp(w)$ gives
$ 0=sum K_(j,ell)=exp(w) sum_(j>=0)(j+1)y^j/j! = exp(w+y)(1+y). $
Consequently $y=-1$.

To recover the first-order balance without assuming a first-order expansion of $b_n$, sum @expansion over $1<=n<=N$. Because $sum K=0$, its first term can be written as a sum of $K_(j,ell)(b_(n-d)-b_n)$. The sum of those differences over $n$ is bounded by $2d sup |b_n|$ by cancellation of the shifted sums. The double sum is therefore bounded independently of $N$. The error terms are summable as well. Divide by $log N$. Since $b_(n-d)->C$ for every fixed $d$, dominated convergence for the logarithmic means now gives
$ 0=sum_(j,ell>=0) K_(j,ell)(D_(j,ell)+a_2 ell w). $
For fixed $j$, summing over $ell$ uses the exponential series with parameter $lambda=w(j+1)$; its normalized first two factorial moments are $lambda$ and $lambda^2$. The resulting polynomial in $j$, before multiplying by $(j+1)y^j/j!$, is
$ j(j-1)+(w+w^2/2)j(j+1)-w-alpha(j+w(j+1))+a_2w^2(j+1)+t(j+w(j+1)+1). $
The linear functional $P mapsto exp(-y)sum_(j>=0)(j+1)y^j P(j)/j!$ at $y=-1$ sends $1,j,j^2$ to $0,-1,1$, respectively, by differentiating the exponential. Thus the preceding identity reduces to
$ 0=2+alpha(1+w)-a_2 w^2-t(1+w). $
Substitution of $a_2=t+2$ proves the theorem.

*Consequence for the registered statement.* The positive solution of $w exp(w)=1$ exists by continuity and is unique by strict increase on the positive half-line. Every $c$ within $10^(-12)$ of $0.1881608377753$ is nonzero. Apply the theorem with $t=0$ to the unique rational formal solution. The asserted equivalent would force two different values of $alpha$. This refutes the registered assertion. For the tabulated sequence the exponent asserted by Václav Kotešovec is the only one compatible with a nonzero factorial-power equivalent. High-order extrapolation of the table gives approximately $0.18816083777531006$; this numerical check does not prove the prefactor or existence of the equivalent.

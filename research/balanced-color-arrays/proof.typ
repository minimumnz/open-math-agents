#set document(title: "The balanced three-row coloring recurrence")
#set page(paper: "a4", margin: (x: 20mm, y: 19mm), numbering: "1")
#set text(size: 11pt)
#set par(justify: true, leading: .55em)
#align(center)[#text(17pt,weight:"bold")[The balanced three-row coloring recurrence]]
#align(center)[An exact generating function for OEIS A264946]

Let $a_n$ count $3 times n$ arrays made from three colors, each used $n$ times, with horizontally adjacent cells different. Identify arrays up to simultaneous relabeling. The sequential first-appearance rule selects one representative of each class. We prove the order-nine recurrence conjectured by Kauers and Koutschan in 2023 and refine the asymptotic conjectured by Kotěšovec to
$ a_n = (27 sqrt(3))/(32 pi) (8^n)/n (1-14/(9n)+O(n^(-2))). $
The recurrence has polynomial coefficients of degree thirteen. The companion certificate verifies its identity using rational polynomial arithmetic.

*From words to two rational arguments.* Mark the colors by $x,y,z$, set $z=(x y)^(-1)$, and write $u=x+y+z$, $v=x y+y z+z x$. Let $p_n$ mark the words of length $n$ with no equal neighbors. The empty-word generating function before modifying its constant term is
$ 1/(1-sum_(b in {x,y,z}) (s b)/(1+s b))=(1+u s+v s^2+s^3)/(1-v s^2-2s^3). $
Indeed all words are obtained by expanding each letter of a proper word into a positive run, which gives the displayed inverse substitution. Equivalently the series for words ending in color $b$ is $s b$ times the series for words not ending in $b$. Set $p_0=3/2$ for the recurrence only. Then $p_1=u$, $p_2=2v$, and $p_n=v p_(n-2)+2p_(n-3)$ for every $n>=3$. Since a monomial of total degree $3n$ becomes constant under $x y z=1$ exactly when its color counts are all $n$, we have $6a_n=[x^0 y^0]p_n^3$ for $n>=1$.

Put $w=v^3$, $A=1+2t+4t^2$, $alpha=t^2/(1-2t)^3$, and $beta=t^2(1+2t)^2/A^3$. Over the splitting field of $lambda^3-v lambda-2$, $p_n$ is a linear combination of the three distinct exponential solutions. The ten unordered triple products of their bases give the denominator of $sum p_n^3 t^n$ (a common denominator suffices):
$ (1-2t)((1-2t)^3-w t^2)(A^3-w t^2(1+2t)^2). $
The all-distinct product is two. The three equal-root cubes are $v lambda_i+2$. The six products with a repeated root are $2lambda_i/lambda_j$ for $i!=j$; pairing reciprocal ratios gives quadratics $A-t v lambda_k$, since $lambda_i/lambda_j+lambda_j/lambda_i=lambda_k^3/2-2$. This proves the factorization. The numerator is determined by the first ten coefficients, which the certificate constructs directly.

*Taking the constant term.* The numerator has degree at most three in $u$. Terms of $u$-degree $i$ have $v$-degree congruent to $i$ modulo three. The two nonconstant denominator factors are linear in $w$. Partial fractions therefore reduce the constant term to rational functions and the values, at $alpha,beta$, of the four series with coefficients
$ H_i(m)=[x^0y^0]u^i v^(3m+r), quad r=i mod 3, quad 0<=i<=3. $
#pagebreak()
Set $h_m=(3m)!/(m!)^3$, $F(z)=sum_(m>=0) h_m z^m$, and $theta=z(dif)/(dif z)$. Expanding the two multinomials gives
$ H_i(m)=sum_(a+b+c=i) (i!)/(a!b!c!) (3m+r)!/((a+j)!(b+j)!(c+j)!), quad j=m-floor(i/3), $
where a term with a negative factorial is zero. For $i=0,1,2,3$ respectively the ratios $H_i(m)/h_m$ are
$ 1, quad (3(3m+1))/(m+1), quad (3(3m+1)(3m+2)(3m+5))/((m+1)^2(m+2)), quad (3(9m^2+18m+4))/((m+1)(m+2)). $
Each ratio is a linear combination of $h_(m+j)/h_m$ and $(m+j)h_(m+j)/h_m$ for $j=0,1,2$, by elementary partial fractions. Shifting the series gives the explicit formula below. Its rational coefficients are computed from the preceding identities in the certificate.
$ G(t)=27/8+6sum_(n>=1)a_n t^n=R+U_1 F(alpha)+V_1(theta F)(alpha)+U_2 F(beta)+V_2(theta F)(beta). $
#text(size:9pt)[
$ R=(44t^2-48t+37)/(8(2t-1)(2t+1)), $
$ U_1=(10t^3-114t^2+120t+1)/(20t(2t-1)^2), $
$ V_1=((8t-1)(46t^4-374t^3+330t^2+22t+1))/(120t^3(2t-1)^2), $
$ U_2=(-3(2t-1)(4t+1)^2(10t^3-6t^2+12t+1))/(20t(2t+1) A^2), $
$ V_2=((2t-1)(4t+1)^2 P(t))/(40t^3(2t+1)^3 A^2), $
$ P(t)=96t^8-1088t^7-704t^6-984t^5-1090t^4-406t^3-54t^2-2t+1. $]

*The recurrence certificate.* Write the conjecture as $sum_(k=0)^9 q_k(n)a_(n+k)=0$, let $D=t(dif)/(dif t)$, and form $L=sum_(k=0)^9 t^(9-k) q_k(D-k)$. Its coefficient of degree $n+9$ on $G$ is six times the conjectured left-hand side for $n>=1$. The ratio of successive $h_m$ gives
$ theta^2 F=(27 z)/(1-27z)(theta F+2F/9). $
Consequently the action of $D$ on a term $U F(g)+V(theta F)(g)$ replaces its two coefficients by $D U+(2/9)J K V$ and $D V+J(U+K V)$, where $J=D g/g$ and $K=27g/(1-27g)$. The rational coefficient becomes $D R$. Applying this rule thirteen times and collecting the terms of $L$ gives zero for all four transcendental coefficients. The remaining polynomial is
#text(size:9pt)[$ -12494327811840t^7-3673279991808t^6-956410882560t^5-41677977600t^4 $ $ +39003007680t^3-35300966400t^2-43192977408t. $]
It has degree seven. This proves the recurrence for every $n>=1$.

#pagebreak()
*The logarithmic singularity.* The binomial series is $F(z)={}_2 F_1(1/3,2/3;1;27z)$. Its differential equation has singularities only at $0,1/27,infinity$, and its specified germ is analytic at zero. The relevant pullbacks satisfy
$ 1-27alpha=((1+t)^2(1-8t))/(1-2t)^3, quad 1-27beta=((1+t)^2(1-2t)^2(1+4t)^2)/A^3. $
In the open disk of radius $1/4$ the only nonremovable candidate singularity of $G$ is $rho=1/8$. At zero the apparent poles in the rational expression cancel by its original definition. After a slit from $rho$ to the boundary, continuation of the defining germ is single-valued.

Write $delta=1-27alpha$ and $kappa=sqrt(3)/(2pi)$. The zero-balanced hypergeometric continuation formula gives $F(alpha)=-kappa f(delta)log delta+$ an analytic function, where $f(delta)=1+(2/9)delta+O(delta^2)$. Here $kappa=1/(Gamma(1/3)Gamma(2/3))$. Since $V_1(rho)=0$ and $delta$ has a simple zero, the simple pole obtained by differentiating $log delta$ is removed. The analytic coefficient of $-kappa log(1-8t)$ in $G$ is
$ W(t)= U_1 f(delta)-V_1(1-delta)f'(delta)
=81/8+63/4 (1-8t)+O((1-8t)^2). $
The first two Taylor coefficients follow by substitution in the rational functions above. Finally the coefficients of $-log(1-s)$ and $(1-s)(-log(1-s))$ at degree $n>=2$ are $1/n$ and $-1/(n(n-1))$. Logarithmic singularity transfer bounds the remaining contribution by $O(8^n/n^3)$. Dividing by six proves the stated expansion.

*Sources and reproducibility.* The problem and recurrence are in #link("https://oeis.org/A264946")[OEIS A264946] and #link("https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.html")[Kauers and Koutschan, JIS 26 (2023)]. The hypergeometric continuation is #link("https://dlmf.nist.gov/15.8.E10")[DLMF 15.8.10] with $m=0$. The accompanying Python certificate uses SymPy over the exact rational function field. It derives the five rational coefficients, checks every coefficient in the differential identity, verifies the first correction and compares with direct row enumeration through width five.

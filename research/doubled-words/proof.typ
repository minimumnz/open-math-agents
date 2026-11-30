#set document(title:"A fourth-order recurrence for doubled words avoiding 1234")
#set page(paper:"a4",margin:(x:22mm,y:19mm),numbering:"1")
#set text(size:11pt)
#set par(justify:true)
#let ct=math.op("CT")
#let divg=math.op("div")
#align(center)[#text(17pt,weight:"bold")[A fourth-order recurrence for doubled words avoiding 1234]]
#align(center)[A polynomial certificate for OEIS A266734 · November 2026]

Let $a_n$ count words with two copies of each of $n$ ordered letters and no strictly increasing subsequence of length four. We prove the recurrence proposed by R. J. Mathar in 2016, at every index $n>=4$. Denote its five published coefficient polynomials by $p_0(n),dots,p_4(n)$ in the order multiplying $a_n,dots,a_(n-4)$. They are printed in #link("https://oeis.org/A266734")[A266734] and embedded in the accompanying certificate. The proof represents $a_n$ by a constant term in two variables, then realizes the proposed combination as a sum of two derivatives with zero constant term.

*The counting functional.* Complementing the alphabet interchanges increasing and decreasing subsequences. Word RSK therefore counts the admissible words by pairs of tableaux of the same shape $lambda$ with at most three rows. The recording tableau is standard; the insertion tableau is semistandard of content $(2^n)$. Their multiplicities are the Schur coefficients of $h_1^(2n)$ and $h_2^n$, respectively: the former by the one-box rule, and the latter by successive horizontal two-strip additions. The desired number is the scalar product of these two symmetric functions in three variables for which the Schur polynomials are orthonormal. Both have degree $2n$.

Put $z=(x y)^(-1)$, $u=x+y+z$, $v=x y+x z+y z$, and
$ W= -(x-y)^2(x-z)^2(y-z)^2/6, quad L(f)=ct_(x,y) W f(u,v). $
This is the Weyl scalar product after replacing the variables of the second factor by their inverses. To see orthogonality directly, multiply the two Schur alternant quotients by the Weyl denominator and cancel the two denominators. The exponents in each alternant are strictly decreasing. A surviving constant term means the two permuted exponent vectors differ by a multiple of $(1,1,1)$. Equality of total degrees forces this multiple to be zero. Only equal partitions survive, each with six equal-sign diagonal terms. Since $h_1=u$ and $h_2(x^(-1),y^(-1),z^(-1))=v^2-u$, the formula becomes
$ a_n=L(P^n), quad P=u^2(v^2-u). $

*Two exact identities.* For $f in QQ[u,v]$ put
$ G_1 f=(2u^2-6v) f_u+(u v-9)f_v, quad G_2 f=(u v-9) f_u+(2v^2-6u)f_v, $
$ B_1 f=G_1 f+8u f, quad B_2 f=G_2 f+8v f. $
Then $L(B_1 f)=L(B_2 f)=0$. Indeed, let $D=(x partial_x,y partial_y)$ be the two Euler derivatives and set $H=mat(2,-1;-1,2)$. For $w=u,v$, the row $(D w)^T H$ contracted with $D f$ is respectively $G_1 f,G_2 f$. Direct Laurent multiplication gives
$ sum_(j=1)^2 D_j (W (H D w)_j)=8 w W. $
Taking the divergence of $W f H D w$ yields the claimed identities because each Euler derivative has zero constant term. The certificate independently verifies the three entries of the derivative pairing, both divergence identities, and $ct W=1$.

*The certificate.* Set $Q=sum_(j=0)^4 p_j(n)P^(4-j)$. The accompanying file specifies two polynomials $A,B in QQ[n,u,v]$, of degree at most fifteen in $u,v$ together and at most six in $n$. Their exact identity is
$ P Q=P(B_1 A+B_2 B)+(n-4)(A G_1 P+B G_2 P). $
One can reproduce their discovery by inserting polynomials of these degrees with unknown coefficients and equating monomials. The supplied lists give a solution, so verification requires only differentiation, multiplication and integer or rational equality tests. With $m=n-4>0$, multiply the identity by $P^(m-1)$ and apply the product rule. The result is $P^m Q=B_1(A P^m)+B_2(B P^m)$. At $m=0$ cancel the nonzero polynomial $P$ directly. Applying $L$ proves $sum_(j=0)^4 p_j(n)a_(n-j)=0$ at every claimed index.

As a separate check, write $M_(i,j)=L(u^i v^j)$. The first divergence identity gives
$ (2i+j+8) M_(i+1,j)=6i M_(i-1,j+1)+9j M_(i,j-1). $
Together with $M_(0,0)=1$ and symmetry under inversion, this computes the coefficients independently of the proposed recurrence. The certificate obtains $1,1,6,90,1879,47024,1331664,dots$ and checks the first five counts against direct enumeration of the words.

#text(size:9pt)[#link("https://oeis.org/A266734")[Mathar's recurrence and sequence data]. #link("https://cs.uwaterloo.ca/journals/JIS/VOL26/Balogh/balogh5.html")[Balogh, JIS 26 (2023), on the restricted RSK sum and its generating function]. #link("https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/sloane75.html")[Ekhad and Zeilberger, general D-finiteness]. The certificate proves the particular order-four operator.]

# A growth bound for divisor symmetry

Write $R(n)$ for the radius in OEIS A093492 and $\tau(m)$ for the number of positive divisors of $m$. As $n$ tends to infinity,

$$
\log\max(2,R(n)) \le (\sqrt{2}+o(1))\sqrt{\log n\,\log\log n}.
$$

In particular $R(n)<n^\varepsilon$ eventually for every fixed $\varepsilon>0$. This leaves open whether $R(n)$ is unbounded. The argument below received an independent mathematical review. The accompanying Lean certificate concerns the numerical witnesses.

## Explicit estimate

Take primes $p,q$ with $q\ge3$ and $p^{q-1}\nmid 2n$. Then

$$
R(n)<p^q\left(1+4(2n)^{1/(q-1)}\right).
$$

**Proof.** Set $K=R(n)$. Among the $K$ integers from $n-K$ through $n-1$, let $H$ count those congruent to $p^{q-1}$ modulo $p^q$. They are positive because $K<n$, and $H\ge\lfloor K/p^q\rfloor$. Each such $m$ has $p$-adic valuation $q-1$. The divisor-count formula therefore gives $q\mid\tau(m)$.

The reflected integer $h=2n-m$ has $\tau(h)=\tau(m)$. Since $q$ is prime, some prime divisor $\ell$ of $h$ satisfies $q\mid(v_\ell(h)+1)$, hence $\ell^{q-1}\mid h$. This $\ell$ differs from $p$ because $v_p(h)=v_p(2n)<q-1$. Also $\ell<Y=(2n)^{1/(q-1)}$ since $h<2n$.

The $H$ reflected integers are consecutive terms of an arithmetic progression with step of absolute value $p^q$. For each eligible $\ell$, this step is invertible modulo $\ell^{q-1}$. At most $H/\ell^{q-1}+1$ terms can be divisible by that prime power. Every term has at least one such divisor. Summing over the eligible primes gives

$$
H\le Y+H\sum_{j=2}^{\infty}j^{-2}
\le Y+H\left(\tfrac14+\int_2^\infty x^{-2}\,dx\right)=Y+\tfrac34 H .
$$

Thus $H\le4Y$. The strict inequality $K<p^q(H+1)$ proves the estimate.

## Choice of primes

Put $L=\log(2n)$. The prime number theorem lets us choose a prime $q\sim\sqrt{2L/\log L}$. Set $y=2L/(q-1)$. If every prime $p\le y$ had $p^{q-1}\mid 2n$, their product with exponent $q-1$ would divide $2n$. This would imply

$$
L\ge(q-1)\sum_{p\le y}\log p=(2+o(1))L,
$$

which is impossible for large $n$. Choose a prime $p\le y$ for which divisibility fails. Then $\log p\le(1/2+o(1))\log L$. Taking logs in the explicit estimate bounds the result by $q\log p+L/(q-1)+\log 5$. Each of the first two terms is at most $(1/\sqrt{2}+o(1))\sqrt{L\log L}$, giving the stated constant.

The subject here is equality of divisor counts at reflected offsets. Related published work treats consecutive integers whose values are all identical. Bibliographic priority for the reflected bound has not been established. [OEIS A093492](https://oeis.org/A093492) · [Lebowitz-Lockard and Vandehey](https://cs.uwaterloo.ca/journals/JIS/VOL26/Lebowitz/lebo10.html) · [Spătaru](https://arxiv.org/abs/2301.04464)

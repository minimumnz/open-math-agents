# Mean values of the two ordered representation counts

Let $D$ be either $\{1,2,4,\ldots\}$ or all positive integers. Write $S_D(X)$ for the number of quadruples $(d,x,y,z)$ with $d\in D$, $0\le x\le y\le z$ and $d^2(1+x^2+y^2)+z^2\le X$. These are respectively the summatory functions of A275656 and A275648. Define

$$
\Omega(d)=\frac{\pi}{4}-\arcsin\frac{1}{\sqrt{2+2d^2}},\qquad
C_D=\frac13\sum_{d\in D}\frac{\Omega(d)}{d^2}.
$$

**Theorem.** As $X\to\infty$ through real values, the two summatory functions satisfy

$$
\begin{aligned}
S_{\{2^k:k\ge0\}}(X) &= C_{\{2^k:k\ge0\}} X^{3/2}+O(X),\\
S_{\mathbb N_{>0}}(X) &= C_{\mathbb N_{>0}} X^{3/2}+
\frac{\pi(1+1/\sqrt2)}{16} X\log X+O(X).
\end{aligned}
$$

The leading constants are approximately $0.143606684284$ and $0.211660754614$. The logarithm is natural. The order condition and the convention allowing equal coordinates affect the constants.

## Proof

For $d\le R=\sqrt X$, put $H=\sqrt{X-d^2}$. With $u=dx$, $v=dy$ and $w=z$, the fixed-$d$ body becomes the intersection of the radius-$H$ ball with $0\le u\le v\le dw$. In spherical coordinates measured from the $w$-axis, the azimuth $\phi$ runs from $\pi/4$ to $\pi/2$. At each $\phi$ the polar angle runs from zero to $\arctan(d/\sin\phi)$. The solid angle is therefore

$$
\int_{\pi/4}^{\pi/2}\left(1-\frac{\sin\phi}{\sqrt{d^2+\sin^2\phi}}\right)\,d\phi=\Omega(d).
$$

Undoing the change of variables gives volume $V_d=H^3\Omega(d)/(3d^2)$. In particular $\Omega(1)=\pi/12$, as expected for one of the 48 ordered signed sectors of a sphere.

**Slicing the wedge.** Temporarily keep $0\le x\le y$ and drop $y\le z$, retaining $z\ge0$. At each integer $0\le z\le H$ the planar slice is the ordered eighth of the disk of radius $r=\sqrt{H^2-z^2}/d$. If $N(r)$ is the number of lattice points in the full closed disk, the ordered sector has exactly

$$
\frac{N(r)}8+\frac{\lfloor r\rfloor}2+\frac{\lfloor r/\sqrt2\rfloor}2+\frac78
$$

points. Interior orbits have size eight, axis and diagonal orbits size four, and the origin size one. By the classical Gauss circle estimate $N(r)=\pi r^2+O(1+r^{2/3})$, the sector count is

$$
\frac{\pi r^2}{8}+\frac{1+1/\sqrt2}{2}r+O(1+r^{2/3}).
$$

Any fixed circle-discrepancy exponent below one suffices for the proof. [Huxley, *Exponential sums and lattice points III*, Proc. London Math. Soc. 87 (2003), 591–609](https://doi.org/10.1112/S0024611503014485)

Both main terms decrease with $z$. Replacing their sums by integrals over $[0,H]$ costs $O((H/d)^2+H/d)$ at fixed $d$. The quadratic term integrates to the wedge volume. The linear term integrates to

$$
\frac{\pi(1+1/\sqrt2)}8\,\frac{H^2}{d},
$$

since $\int_0^H\sqrt{H^2-z^2}\,dz=\pi H^2/4$. Summing the slice remainders contributes $O((1+H)(1+(H/d)^{2/3}))$ per $d$.

**Restoring the order.** The part to subtract has $0\le z<y$ and lies inside a cube of side $H/d$. It is convex, and its lattice count differs from its volume by $O((1+H/d)^2)$ with an absolute constant. To see this, replace each of the three coordinate sums by an integral in turn. At each replacement the remaining one-dimensional fiber is an interval, whose count and length differ by at most two, including with an open endpoint. The other two coordinates contribute at most $O((1+H/d)^2)$ under any mixture of summation and integration. This subtraction therefore changes the main volume from the wedge volume to $V_d$, with total error $O(X)$ over all $d\le R$.

**Summing over multipliers.** All error terms are absolutely summable to $O(X)$ even for the larger set of multipliers. In particular the circle remainders sum to at most a constant times

$$
(1+R)\sum_{1\le d\le R}\big(1+(R/d)^{2/3}\big)=O(R^2).
$$

Also $|H^3-R^3|\le(3/2)Rd^2$. After division by $d^2$, replacing $H^3$ by $R^3$ costs $O(R)$ per multiplier, and extending the volume series beyond $R$ costs $O(R^3\sum_{d>R}d^{-2})=O(X)$. This accounts for $C_D X^{3/2}$.

The remaining main term is a constant multiple of $\sum_{d\in D,\ d\le R}(X/d-d)$. For powers of two this sum is $O(X)$. For all positive integers it equals $X\log R+O(X)=\tfrac12X\log X+O(X)$. The coefficient of $X\log X$ follows. This also identifies its two sources as the axis and diagonal in the planar slices.

## Exact counts for comparison

| Inclusive $X$ | $\sum_{n\le X}P(n)$, powers of two | $\sum_{n\le X}A(n)$, all multipliers |
| ---: | ---: | ---: |
| 10,000 | 154,311 | 237,166 |
| 1,000,000 | 144,687,355 | 215,718,619 |
| 100,000,000 | 143,714,878,160 | 212,220,218,058 |

These totals can be reproduced with `check_tables.py --sums` as described in the [research note](README.md). The calculation sums the length of the integer interval for $z$ at each feasible $(d,x,y)$, including both endpoints.

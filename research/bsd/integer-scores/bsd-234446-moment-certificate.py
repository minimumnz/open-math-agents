"""Check a uniform lower bound for the Mellin moments of 234446.a1.

Run with Python 3, without -O. The default calculation uses the standard library.
Pass --central-cluster with python-flint installed for the complex zero count.
Pass --off-axis to also check the larger zero count and the prime-moment test.
Pass --prime-test for the finite sums of ordinary prime traces. Add --gp PATH
to use PARI/GP for the larger sums, which need point counts up to one million.
Pass --twist41 to enclose the central L-value of the quadratic twist by 41.
Pass --twist201 --gp PATH to enclose the second derivative for the twist by 201.
For the newform f(t) = sum a_n exp(-2*pi*n*t/sqrt(234446)) put
M_k = integral from 1 to infinity of f(t) * log(t)^(2*k) dt.
The script verifies M_(j+2) > 7800 * log(70)^(2*j) for all integers j >= 0
by checking the finite estimates in weightedMomentLowerBound.

The curve is [1,-1,0,-79,289]. Modularity identifies its Euler coefficients
with the newform coefficients. The Hasse bound and the Euler recurrence give
|a_n| <= d(n)*sqrt(n) <= 2*n. These mathematical inputs are external.
"""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
from math import factorial, isqrt

SCALE = 10**24
CONDUCTOR = 234446
LIMIT = 1800


def ceil_div(n, d):
    return -((-n) // d)


def coefficients(limit=LIMIT):
    """Compute a_n by counting fibers of the curve modulo each prime."""
    spf = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if spf[p] == p:
            for n in range(p * p, limit + 1, p):
                if spf[n] == n:
                    spf[n] = p

    a = [0] * (limit + 1)
    a[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        if n == 2:
            # At the bad prime count the singular model, including infinity.
            points = 1 + sum((y*y + x*y - x**3 + x*x + 79*x - 289) % 2 == 0
                             for x in range(2) for y in range(2))
            a[n] = 3 - points
        elif n == p:
            chi = [-1] * p
            chi[0] = 0
            for y in range(1, p):
                chi[y*y % p] = 1
            a[n] = -sum(chi[(4*x**3 - 3*x*x - 316*x + 1156) % p] for x in range(p))
        else:
            m = n // p
            a[n] = a[p] * a[m]
            if m % p == 0 and CONDUCTOR % p:
                a[n] -= p * a[m // p]
    return a


def multiply(x, y):
    """Multiply closed fixed-point intervals, rounding outwards."""
    products = [a*b for a in x for b in y]
    return min(products) // SCALE, ceil_div(max(products), SCALE)


def power(x, n):
    result = (SCALE, SCALE)
    while n:
        if n % 2:
            result = multiply(result, x)
        x = multiply(x, x)
        n //= 2
    return result


def endpoint(value, function, upper):
    # exp and ln are correctly rounded by decimal. At precision 64 every
    # value used here has absolute rounding error below one fixed-point ulp.
    result = getattr(value, function)() * SCALE
    return int(result) + (1 if upper else -1)


def normalized_form(q, d, coeff):
    """Enclose f(q)/q, including its infinite tail, also at q=0 by continuity."""
    v = (0, 0)
    for a in reversed(coeff[1:d+1]):
        lo, hi = multiply(v, q)
        v = lo + a*SCALE, hi + a*SCALE
    u = q[1]
    assert 0 <= q[0] <= u < SCALE
    # sum_{n>d} 2*n*u^(n-1) <= 2*(d+1)*u^d/(1-u)^2 in real units.
    err = ceil_div(2*(d+1)*power((u, u), d)[1]*SCALE**2, (SCALE-u)**2)
    return v[0] - err, v[1] + err


def form_on_cell(left, right, d, coeff):
    # 484.1 < sqrt(N) < 484.3 and 3.14159 < pi < 3.14160 give these
    # exact outward bounds on alpha. Cell endpoints are dyadic.
    q = (endpoint(-Decimal('.01299')*right, 'exp', False),
         endpoint(-Decimal('.01297')*left, 'exp', True))
    return multiply(q, normalized_form(q, d, coeff))


def lower_integral(start, stop, cells_per_unit, negative_part, coeff):
    total = 0
    for i in range(start*cells_per_unit, stop*cells_per_unit):
        left = Decimal(i) / cells_per_unit
        right = Decimal(i+1) / cells_per_unit
        d = min(LIMIT, max(12, LIMIT*cells_per_unit // i))
        f = form_on_cell(left, right, d, coeff)
        if negative_part:
            f = min(f[0], 0), min(f[1], 0)
        logs = (max(0, endpoint(left, 'ln', False)), endpoint(right, 'ln', True))
        total += multiply(f, power(logs, 4))[0]
    return total // cells_per_unit


def central_cluster():
    """Bound the quadratic Taylor coefficient and isolate the four central zeros.

    Write F(z) = Lambda(1+z) = 2 integral f(t) cosh(z log t) dt for t >= 1.
    This uses modularity and root number +1. The model has discriminant
    4*117223 and multiplicative reduction at both bad primes. It is nonsplit
    at 2 and split at 117223 (minus c6 is a nonzero square modulo 117223).
    F(0)=0 follows from the classical analytic-rank-zero theorem: reduction
    at 3 and 5 gives group orders 7 and 10, ruling out rational torsion
    prime by prime. The affine rational point (-10,7) thus has infinite order.

    F is even. Its quadratic coefficient is M_1 and its quartic coefficient
    is M_2/12 > 650. The unit-circle bound below bounds every coefficient by
    Cauchy's estimate. At every radius r in [10^-39,1/16], division by r^4
    bounds the quadratic term by 40 and the tail by 128000/255. Their sum
    is less than 650, so Rouche's theorem gives exactly four interior zeros
    (with multiplicity) and no zeros on the circle.
    """
    from flint import acb, acb_poly, arb, ctx

    ctx.prec = 320
    alpha = 2*arb.pi()/arb(CONDUCTOR).sqrt()
    cutoff = 16384
    coeff = coefficients(cutoff)
    assert 4-coeff[3] == 7 and 6-coeff[5] == 10
    assert coeff[2] == -1 and pow(232605, (117223-1)//2, 117223) == 1
    x, y = -10, 7
    assert y*y+x*y == x**3-x*x-79*x+289

    moment = arb(0)
    left = 1
    while left < cutoff:
        right = 2*left
        degree = cutoff//left
        polynomial = acb_poly(coeff[:degree+1])
        q = (-alpha*left).exp()
        # Bound the omitted Fourier terms uniformly on the real panel.
        error = left*arb(right).log()**2 * 2*(degree+1)*q**(degree+1)/(1-q)**2

        def integrand(z, analytic):
            return z.log(analytic=analytic)**2 * polynomial((-alpha*z).exp())

        piece = acb.integral(integrand, left, right,
                             abs_tol=arb('1e-75'), rel_tol=arb('1e-75'))
        assert piece.is_finite()
        moment += piece.real + arb(0, error.upper())
        left = right

    # On the remaining ray q < 1/2, so |f| <= 8q and log(t)^2 <= t^2.
    q_end = (-alpha*cutoff).exp()
    assert q_end < arb(1)/2
    tail = 8*q_end*(cutoff**2/alpha + 2*cutoff/alpha**2 + 2/alpha**3)
    moment += arb(0, tail.upper())
    assert abs(moment) < arb('4e-77')

    # |cosh(z log t)| <= t on the unit circle. Integrate
    # 4 sum n*t*exp(-alpha*n*t) termwise and use exp(alpha)-1 >= alpha.
    cauchy_bound = 4/alpha**2 * (1-(1-(-alpha).exp()).log())
    assert cauchy_bound < 128000 and 40*255+128000 < 650*255
    print("Quadratic coefficient enclosure:", moment)
    print("All Taylor coefficients bounded in absolute value by 128000.")
    print("Four zeros counted with multiplicity inside radius 1e-39.")


def scaled_taylor(alpha, cutoff, scale, terms, tolerance):
    """Enclose coefficients of F(scale*z) in even powers of z."""
    from flint import acb, acb_poly, arb

    coeff = coefficients(cutoff)
    values = [arb(0) for _ in range(terms)]
    left = 1
    while left < cutoff:
        degree = cutoff // left
        q = (-alpha*left).exp()
        polynomial = acb_poly(coeff[:degree+1])
        # Every (scale*log(t))^j/j! is at most t^scale on the panel.
        error = 2*left*(2*left)**scale * 2*(degree+1)*q**(degree+1)/(1-q)**2
        for k in range(2, terms):
            denom = factorial(2*k)

            def integrand(z, analytic):
                return (2*(scale*z.log(analytic=analytic))**(2*k)
                        * polynomial((-alpha*z).exp()) / denom)

            piece = acb.integral(integrand, left, 2*left,
                                 abs_tol=tolerance, rel_tol=tolerance)
            assert piece.is_finite()
            values[k] += piece.real + arb(0, error.upper())
        left *= 2

    assert (-alpha*cutoff).exp() < arb(1)/2
    # Integrate 16*t^scale*exp(-alpha*t) on the remaining ray by parts.
    tail = 16*(-alpha*cutoff).exp()*sum(
        factorial(scale)//factorial(scale-i) * cutoff**(scale-i)/alpha**(i+1)
        for i in range(scale+1))
    values = [v + arb(0, tail.upper()) for v in values]
    values[0] = arb(0)
    values[1] = scale**2 * arb(0, '4e-77')  # proved by central_cluster()
    return values


def boundary_winding(evaluate):
    """Count crossings of the positive real ray with argument increasing."""
    from flint import arb

    def ball(q):
        return arb(q.numerator)/q.denominator

    def sign(x):
        return 1 if x > 0 else -1 if x < 0 else 0

    def crossings(left, right):
        a, b = ball(left), ball(right)
        enclosure = evaluate(a.union(b))
        # Each accepted image arc and its chord lie in one open half-plane,
        # so replacing these arcs by their chords preserves the winding.
        if sign(enclosure.imag) or enclosure.real < 0:
            return 0
        if enclosure.real > 0:
            first, last = sign(evaluate(a).imag), sign(evaluate(b).imag)
            assert first and last
            return (last-first)//2
        assert right-left > Fraction(1, 2**25), "subdivision exhausted"
        middle = (left+right)/2
        return crossings(left, middle) + crossings(middle, right)

    # Offset the endpoints from the symmetry axes. These 64 arcs cover one turn.
    return sum(crossings(Fraction(3*j+1, 192), Fraction(3*j+4, 192))
               for j in range(64))


def off_axis():
    """Certify the estimates for the off-axis prime moments of 234446.a1.

    For z=(13+i)/25 and c_n from -L'/L, set
    J_m = -z^(m+1)/m! sum c_n (log n)^m n^(-1-z).
    If the central order is four, J_m tends to four. If the order is two,
    |J_m| tends exponentially to infinity. The same dichotomy holds for
    z=4+i/8. Both defining series converge absolutely for each fixed m.

    For the first anchor, subtract the principal parts at the four zeros
    from -L'/L. Taylor's formula and Cauchy's inequality give J_m as the sum
    of (z/(z-beta))^(m+1) over them, with error at most 110*(9/10)^m.
    With a double central zero, evenness and reality put the other two at
    +/-beta on the real or imaginary axis. The anchor has a nonzero projection
    on both axes. Since 0 < |beta| < 1e-39, exactly one of that pair is closer
    to the anchor than the origin, so a unique growing term dominates.
    """
    from flint import acb, acb_poly, arb, ctx

    ctx.prec = 160
    alpha = 2*arb.pi()/arb(CONDUCTOR).sqrt()
    scale = 3
    terms = 49
    values = scaled_taylor(alpha, 8192, scale, terms, arb('1e-17'))
    polynomial = acb_poly(values)
    # On |z|=4, |cosh(z log t)| <= t^4. Integrating the majorant
    # 4*t^4*exp(-alpha*t)/(1-exp(-alpha))^2 gives this Cauchy bound.
    max4 = 96/(alpha**5*(1-(-alpha).exp())**2)

    def remainder(radius):
        u = radius/4
        return max4*u**(2*terms)/(1-u*u)

    def outer_arc(turns):
        z = outer*acb(0, 2*arb.pi()*turns).exp()
        box = arb(0, remainder(outer).upper())
        return polynomial((z/scale)**2) + acb(box, box)

    outer = arb(9)/4
    winding = boundary_winding(outer_arc)
    assert winding == 6
    heights = [arb('1.7335322471'), arb('1.7335322472')]
    endpoints = [polynomial(-(h/scale)**2).real + arb(0, remainder(h).upper())
                 for h in heights]
    assert endpoints[0] > 0 and endpoints[1] < 0
    print("Six zeros inside radius 9/4. The two outside the central cluster are")
    print("simple and have imaginary heights +/-h, 1.7335322471 < h < 1.7335322472.")

    radius = arb(9)/8
    tail = remainder(radius)
    for j in range(1024):
        angle = 2*arb.pi()*arb(j).union(arb(j+1))/1024
        z = radius*acb(0, angle).exp()
        w = z*z
        mult = 1/(w*w*w.exp())
        lower = (polynomial(w/scale**2)*mult).real.lower() - tail*abs(mult).upper()
        assert lower > 339
    # Re(F/(z^4 exp(z²))) > 339 on the boundary. Use Cauchy for the
    # derivative tail, and then the maximum principle after removing the poles.
    u = radius/4
    deriv_tail = (max4/radius*u**(2*terms)
                  * (2*terms/(1-u*u) + 2*u*u/(1-u*u)**2))
    deriv_bound = deriv_tail + sum(
        2*k*abs(values[k])*(radius/scale)**(2*k)/radius for k in range(1, terms))
    min_modulus = 339*radius**4*(-radius**2).exp()
    cluster = arb('1e-39')
    assert deriv_bound/min_modulus + 4/(radius-cluster) < 191

    anchor = acb(13, 1)/25
    disk = arb(7)/12
    assert abs(anchor)+disk < radius and abs(anchor)+cluster < disk
    sigma = 1+anchor.real-disk
    assert sigma > arb('0.93')
    # For psi(1+z), use -gamma + sum z/((j+1)(j+1+z)).
    # j+Re(1+z) >= min(1,sigma)*(j+1), and zeta(2)<2.
    assert sigma < 1 and 1+2*(abs(anchor)+disk)/sigma < 4 and abs(alpha.log()) < 5
    assert 191+4+5 < 201 and 201*abs(anchor) < 110
    ratio = arb(9)/10
    assert abs(anchor)/disk < ratio
    # An order-m central-cluster term differs from 1 by at most
    # (m+1)*eta/(1-eta)^(m+2), by integrating the derivative along a segment.
    m = 512
    eta = cluster/abs(anchor)
    error = 110*ratio**m + 4*(m+1)*eta/(1-eta)**(m+2)
    assert error < arb('5e-22')
    print("At z=(13+i)/25, |J_512-4| < 5e-22.")

    # At z=4+i/8, the disk of radius 4.04 includes the cluster. Both
    # isolated noncentral zeros are farther away. Every remaining zero beta
    # satisfies Re(beta)<=1/2 by the Euler product (as measured from s=1).
    # Hence |beta-z|² >= |z|² + |beta|² - 4 - |beta|/4.
    # The latter lower bound increases for |beta|>=9/4.
    far_anchor = acb(4, arb(1)/8)
    far_disk = arb('4.04')
    assert abs(far_anchor)+cluster < far_disk
    assert 16+(heights[0]-arb(1)/8)**2 > far_disk**2
    assert abs(far_anchor)**2 + outer**2-4-outer/4 > far_disk**2
    assert 1+far_anchor.real-far_disk > 0  # no gamma singularities
    print("The same rank dichotomy holds at s=5+i/8.")


def check_modified_traces(pairs):
    """Construct the two abstract systems in high-rank team note 579837.

    The resulting Euler product for sign e is
    L(E,s) zeta(s)^(2e) / L(E,s+1/2) times an exponential of a holomorphic
    function on Re(s)>5/6. Its central order differs from E's by -2e.
    These are integer Euler factors. No global elliptic realization is assumed.

    The linear prime coefficient of the quotient after these corrections is
    e*d_p - 2e + a_p/sqrt(p). In each dyadic block the eligible primes have
    prefix rounding error <M, and the dyadic approximation costs O(1/sqrt(p))
    per prime. Ineligible primes have target weight <M/sqrt(p). Since M=p^o(1)
    the discrepancy through x is O_eps(x^(1/2+eps)), giving holomorphy of its
    prime series for Re(s)>1/2 by partial summation. The changes in the square
    traces are O_eps(p^(1/2+eps)), and all terms of exponent >=3 converge on
    Re(s)>5/6. This proves the product identity by taking logarithms first in
    the common half-plane of absolute convergence. At 1 the shifted L-value is
    nonzero by the zero count. Fixed-modulus agreement follows since M contains
    the factorial of an index tending to infinity.
    """
    for direction in (1, -1):
        last_block = None
        modified = 0
        for p, a in pairs:
            if p <= 128 or CONDUCTOR % p == 0:
                continue
            block = p.bit_length()-1
            if block != last_block:
                unit = 2**block
                modulus = 4*factorial(isqrt(block))
                target = paid = 0
                last_block = block
            if (a+direction*modulus)**2 > 4*p:
                continue
            root = isqrt(p)+1
            weight = (2*root-direction*a)*unit//root
            assert 0 <= weight <= 4*unit
            target += weight
            step = modulus * (target//(unit*modulus)) - paid
            assert step in (0, modulus)
            paid += step
            assert 0 <= target-paid*unit < unit*modulus
            new_trace = a+direction*step
            assert new_trace**2 <= 4*p and (new_trace-a) % modulus == 0
            modified += bool(step)
        assert modified > 0
        print(f"Verified {modified} modified prime traces for sign {direction:+d}.")


def prime_test(gp):
    """Check finite sums T_m from point counts at good primes.

    T_m = -4^(m+1)/m! sum_{p<=2^m, p good} a_p (log p)^(m+1)/p^5.
    The curve has analytic rank four iff 3 < T_m < 4 for infinitely many m.

    For the full prime-power moments at the real anchor s=5, the contribution
    of a zero 1+b is (4/(4-b))^(m+1). The six-zero count proved by off_axis()
    puts only the central cluster in a disk around 5 of radius >4, by the same
    geometry as for the anchor 5+i/8. Four central zeros give limit 4. A double
    central zero and an imaginary pair give limit 2. A real pair gives +infinity.

    Higher powers k>=3 give a holomorphic remainder on Re(s)>5/6. For good
    p let A,B be the unnormalized Frobenius roots, AB=p. At u=2s-1 the
    first-prime coefficient in -L'/L(Sym^2 E,u) minus that in -zeta'/zeta(u)
    is ((A*A+B*B)/p) log p. All higher powers in that difference converge
    for Re(u)>1/2. Finite bad factors are holomorphic near the disk of interest.
    The unitary symmetric-square L-value at 1 is nonzero by the modular-degree
    formula (Watkins, https://magma.maths.usyd.edu.au/~watkins/papers/degphi.pdf).
    The good-prime-square sum therefore has residue -1/2 at s=1. Subtracting
    this pole leaves a function holomorphic on a neighborhood of the closed
    disk |s-5|<=4, since its only point on Re(s)=1 is s=1. Cauchy's estimate
    gives 1/2 + O(theta^m), theta<1, for the normalized square contribution.
    The corresponding ordinary prime limits are thus 7/2, 3/2, or +infinity.
    By the Hasse estimate, the cutoff at 2^m incurs an error bounded by
    (8/3)(m+1)(2/3)^m, as proved in BSDPrimeMomentTail.lean.
    """
    from flint import arb, ctx

    ctx.prec = 100
    limit = 1_000_000 if gp else 8192
    max_m = 24 if gp else 13
    mask = bytearray([1])*(limit+1)
    mask[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if mask[p]:
            mask[p*p::p] = bytes((limit-p*p)//p+1)
    primes = [p for p in range(2, limit+1) if mask[p]]
    if gp:
        from subprocess import run

        program = ('E=ellinit([1,-1,0,-79,289]);\n'
                   f'forprime(p=2,{limit},print(p," ",ellap(E,p)));\nquit\n')
        result = run([gp, '-fq'], input=program, text=True, capture_output=True, check=True)
        assert not result.stderr.strip(), result.stderr
        pairs = [tuple(map(int, line.split())) for line in result.stdout.splitlines()]
        assert [p for p, _ in pairs] == primes
        direct = coefficients(8192)
        assert all(a == direct[p] for p, a in pairs if p <= 8192)
    else:
        direct = coefficients(limit)
        pairs = [(p, direct[p]) for p in primes]

    sums = [arb(0) for _ in range(max_m+1)]
    for p, a in pairs:
        if CONDUCTOR % p == 0:
            continue
        assert a*a <= 4*p
        logp = arb(p).log()
        term = -4*a*logp/arb(p)**5
        for m in range(max_m+1):
            if p <= 2**m:
                sums[m] += term
            term *= 4*logp/(m+1)

    hits = []
    for m, partial in enumerate(sums):
        error = arb(0)
        if limit < 2**m:
            # Decreasing majorant beyond limit. Sum over all integers and
            # integrate 2*t^(-9/2)*log(t)^(m+1) from limit to infinity.
            h = m+1
            log_limit = arb(limit).log()
            assert h < arb(9)/2*log_limit
            rate = arb(7)/2
            integral = arb(limit)**(-rate)*sum(
                factorial(h)//factorial(h-j)*log_limit**(h-j)/rate**(j+1)
                for j in range(h+1))
            error = 2*4**(m+1)*integral/factorial(m)
        enclosure = partial + arb(0, error.upper())
        if 3 < enclosure and enclosure < 4:
            hits.append(m)
            print(f"3 < T_{m} < 4:", enclosure)
        else:
            assert enclosure < 3 or enclosure > 4
    assert hits == ([6, 7, 21, 22, 23, 24] if gp else [6, 7])
    check_modified_traces(pairs)


def twist_coefficients(primes, limit, gp):
    """Apply the primitive quadratic character of an odd fundamental discriminant."""
    from math import prod

    d = prod(primes)
    assert d % 4 == 1
    chi = [1] * d
    for p in primes:
        local = [0] + [-1] * (p-1)
        for y in range(1, p):
            local[y*y % p] = 1
        chi = [a*local[n % p] for n, a in enumerate(chi)]
    if gp:
        from subprocess import run

        program = (f'E=ellinit([1,-1,0,-79,289]); T=ellminimalmodel(elltwist(E,{d}));\n'
                   f'A=ellan(E,{limit}); B=ellan(T,{limit});\n'
                   f'for(n=1,{limit},print(A[n]," ",B[n]));\nquit\n')
        result = run([gp, '-fq', '-s', '120M'], input=program, text=True, capture_output=True, check=True)
        assert not result.stderr.strip(), result.stderr
        coeff = [0]
        for n, line in enumerate(result.stdout.splitlines(), start=1):
            a, b = map(int, line.split())
            assert b == a * chi[n % d]
            coeff.append(b)
        assert len(coeff) == limit+1
        return coeff
    return [a * chi[n % d] for n, a in enumerate(coefficients(limit))]


def twist41(gp):
    """Enclose L(E^41,1) by the split Mellin series for root number +1."""
    from flint import arb, ctx

    ctx.prec = 100
    limit = 100_000 if gp else 32_768
    coeff = twist_coefficients([41], limit, gp)
    # Splitting the Mellin integral at 1/sqrt(N) gives 2 sum a_n q^n/n.
    q = (-2 * arb.pi() / arb(CONDUCTOR * 41**2).sqrt()).exp()
    total = arb(0)
    for n in range(limit, 0, -1):
        total = arb(coeff[n])/n + q*total
    tail = 4*q**(limit+1)/(1-q)
    enclosure = 2*q*total + arb(0, tail.upper())
    assert 14 < enclosure and enclosure < 16
    if gp:
        assert arb("14.856107047") < enclosure and enclosure < arb("14.856107049")
    print("Central L-value of the twist by 41:", enclosure)


def twist201(gp):
    """Enclose L''(E^201,1) using a trapezoidal rule on the entire real line.

    Write f(t)=sum b_n exp(-alpha*n*t), alpha=2*pi/sqrt(N) and
    G(z)=z^2 exp(z) f(exp(z)). The root-positive functional equation makes G
    even throughout |Im z|<pi/2. For x>=0, |b_n|<=2n and
    sum n exp(-n*u) = 1/(4*sinh(u/2)^2) <= 1/u^2 imply
    |G(x+iy)| <= 2*(x^2+y^2)*exp(-x)/(alpha*cos(y))^2.
    Shifting the Fourier integral to either edge of |Im z|<=a and applying
    Poisson summation bounds the infinite trapezoidal error by
    2*M/(exp(2*pi*a/h)-1), where M=4*(2+a^2)/(alpha*cos(a))^2.
    Positive rational rank gives L(1)=0 by the analytic-rank-zero theorem,
    and evenness gives L'(1)=0. Thus L''(1)=alpha*integral G(x) dx.
    """
    from flint import arb, ctx

    ctx.prec = 100
    limit = 600_000
    b = twist_coefficients([3, 67], limit, gp)
    alpha = 2*arb.pi()/arb(CONDUCTOR*201**2).sqrt()
    a, h, stop = arb(1)/2, arb(1)/12, 48
    boundary = 4*(2+a*a)/(alpha*a.cos())**2
    error = 2*boundary/((2*arb.pi()*a/h).exp()-1)
    # Bound the omitted samples by the integral of the decreasing majorant.
    error += 4*(stop**2+2*stop+2)*arb(-stop).exp()/alpha**2
    samples = arb(0)
    for k in range(1, 12*stop+1):
        x = k*h
        t = x.exp()
        q = (-alpha*t).exp()
        # The exact geometric tail below is valid for every choice of count.
        count = min(limit, max(1, int(48/float(alpha*t))))
        poly = arb(0)
        for n in range(count, 0, -1):
            poly = b[n] + q*poly
        tail = 2*q**(count+1)*((count+1)/(1-q)+q/(1-q)**2)
        weight = 2*h*x*x*t
        samples += weight*q*poly
        error += weight*tail
    enclosure = alpha*(samples + arb(0, error.upper()))
    assert arb("108.95806588") < enclosure and enclosure < arb("108.95806591")
    print("Second central L-derivative of the twist by 201:", enclosure)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the certificate checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--central-cluster", action="store_true")
    parser.add_argument("--off-axis", action="store_true")
    parser.add_argument("--prime-test", action="store_true")
    parser.add_argument("--twist41", action="store_true")
    parser.add_argument("--twist201", action="store_true")
    parser.add_argument("--gp", help="PARI/GP executable for the larger prime or twist calculation")
    args = parser.parse_args()
    if args.gp and not (args.prime_test or args.twist41 or args.twist201):
        parser.error("--gp requires --prime-test, --twist41, or --twist201")
    if args.twist201 and not args.gp:
        parser.error("--twist201 requires --gp PATH to compute 600000 Fourier coefficients")
    coeff = coefficients()
    assert coeff[1:11] == [1, -1, -3, 1, -4, 3, -5, -1, 6, 4]
    with localcontext() as ctx:
        ctx.prec = 64
        assert endpoint(-Decimal('.01297')*70, 'exp', True) < 420*SCALE//1000
        for i in range(420):
            interval = (i*SCALE//1000, (i+1)*SCALE//1000)
            assert normalized_form(interval, 32, coeff)[0] > 0

        # Drop positive mass below 70 and after 500. The integrand is
        # nonnegative on [70,infinity) by the normalized-form check above.
        low = lower_integral(1, 70, 8, True, coeff)
        high = lower_integral(70, 500, 2, False, coeff)
        print("Lower bounds for the two integrals (rounded down to integers):",
              low // SCALE, high // SCALE)
        print("Combined lower bound (rounded down):", (low+high) // SCALE)
        assert low+high > 7800*SCALE
    if args.central_cluster or args.off_axis:
        central_cluster()
    if args.off_axis:
        off_axis()
    if args.prime_test:
        prime_test(args.gp)
    if args.twist41:
        twist41(args.gp)
    if args.twist201:
        twist201(args.gp)


if __name__ == '__main__':
    main()

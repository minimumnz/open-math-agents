"""Check the existing quadratic spline criterion on the twist d = 10569109.

Every integer below is exact. Each state component divided by SCALE bounds
the corresponding component of BSDQuadraticSpline.run divided by its own
positive precision P from above, for every P. The updates preserve this
order because addition and the piecewise-linear move are increasing,
move is positively homogeneous, and ceiling bounds floor from above.
A negative upper value forces the validity test to fail by that interval.
The second check encloses the actual profile using bounds for log(1+1/n).
"""

from math import isqrt

TWIST = 10_569_109
LIMIT = 2_000_000
SCALE = 2**60


def jacobi(a, n):
    sign = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        a, n = n, a
        if a % 4 == n % 4 == 3:
            sign = -sign
        a %= n
    return sign if n == 1 else 0


def coefficients(d, limit):
    # The primary Eisenstein lattice formula in BSDFermatCubicCoefficients.
    radius = isqrt(4 * limit // 3)
    result = [0] * (limit + 1)
    for x in range(-radius + (1 + radius) % 3, radius + 1, 3):
        for y in range(-radius + radius % 3, radius + 1, 3):
            norm = x * x - x * y + y * y
            if norm <= limit:
                result[norm] += x
    return [jacobi(n, d) * a if a else 0 for n, a in enumerate(result)]


def ceil_div(a, b):
    return -((-a) // b)


def move_upper(n, z):
    return ceil_div(z, n + 1 if z >= 0 else n)


def first_negative_upper(coeffs):
    mass = linear = value = 0
    for n in range(1, len(coeffs)):
        adjusted = 8 * coeffs[n] - int(n == 1)
        mass += ceil_div(SCALE * adjusted, n)
        increment = move_upper(n, mass)
        value += 2 * move_upper(n, linear) + move_upper(n, increment)
        linear += increment
        if value < 0:
            return n, value
    raise ValueError("All upper values in the selected range were nonnegative")


def log_gap_bounds(n):
    """Return outward bounds scaled by SCALE for log(1+1/n).

    With v=2n+1 the first two terms of 2*atanh(1/v) give the
    lower bound. The remaining geometric majorant is
    2/(5*v**3*(v*v-1)).
    """
    v = 2 * n + 1
    den = 3 * v**3
    num = 6 * v * v + 2
    tail_factor = 5 * (v * v - 1)
    lower = SCALE * num // den
    upper = ceil_div(SCALE * (num * tail_factor + 6), den * tail_factor)
    return lower, upper


def log_profile_upper(coeffs):
    # At each knot, advance the true adjusted quadratic profile by expanding
    # (x+h)^2. The branch on the sign chooses an upper bound for h*z.
    mass = linear = value = 0
    for n in range(1, len(coeffs)):
        lo, hi = log_gap_bounds(n)

        def move(z):
            return ceil_div(z * (hi if z >= 0 else lo), SCALE)

        mass += ceil_div(SCALE * (8 * coeffs[n] - int(n == 1)), n)
        increment = move(mass)
        value += 2 * move(linear) + move(increment)
        linear += increment
    return value


if __name__ == "__main__":
    a = coefficients(TWIST, LIMIT)
    interval, upper = first_negative_upper(a)
    print(f"At interval {interval} the normalized spline value is at most {upper}/{SCALE}.")
    endpoint = log_profile_upper(a)
    print(f"At the knot log({LIMIT + 1}) the true adjusted profile is at most {endpoint}/{SCALE}.")
    assert upper < 0 and endpoint < -11 * SCALE

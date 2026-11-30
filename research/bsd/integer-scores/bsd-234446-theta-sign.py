"""Certify both sign changes of the weight-two theta series of 234446.a1.

Run with Python 3. Only integer arithmetic is used. The analytic input for the
tail is |a_n| <= 2n, from the elliptic Euler recurrence and the Hasse bound.
The coefficient calculation counts points on y²+xy = x³-x²-79x+289.
"""

from math import isqrt


SCALE = 10**27
CUTOFF = 2200
CONDUCTOR = 234446


def coefficients(limit):
    smallest = list(range(limit + 1))
    for prime in range(2, isqrt(limit) + 1):
        if smallest[prime] == prime:
            for multiple in range(prime**2, limit + 1, prime):
                smallest[multiple] = min(smallest[multiple], prime)
    values = [0] * (limit + 1)
    values[1] = 1
    for n in range(2, limit + 1):
        prime = smallest[n]
        m = n // prime
        if n == 2:
            affine_count = sum((y*y + x*y - x**3 + x*x + 79*x - 289) % 2 == 0
                               for x in range(2) for y in range(2))
            values[n] = 2 - affine_count
        elif n == prime:
            squares = {y*y % prime for y in range(1, prime)}
            trace = 0
            for x in range(prime):
                discriminant = (4*x**3 - 3*x*x - 316*x + 1156) % prime
                if discriminant:
                    trace += -1 if discriminant in squares else 1
            values[n] = trace
        else:
            values[n] = values[prime] * values[m]
            if m % prime == 0 and CONDUCTOR % prime:
                values[n] -= prime * values[m // prime]
    return values


def ceil_div(n, d):
    return -((-n) // d)


def upper_power(q, n):
    """Upper bound for (q/SCALE)^n, scaled outwards by SCALE."""
    power = SCALE
    while n:
        if n & 1:
            power = ceil_div(power*q, SCALE)
        q = ceil_div(q*q, SCALE)
        n //= 2
    return power


def enclosure(left, right, polynomial, derivative):
    """Bound G(q) or G'(q) for G(q)=sum a_n q^(n-1) on a closed cell."""
    lower = upper = 0
    for coefficient in reversed(polynomial):
        lower = lower * (right if lower < 0 else left) // SCALE + coefficient*SCALE
        upper = ceil_div(upper * (left if upper < 0 else right), SCALE) + coefficient*SCALE
    d = CUTOFF
    if derivative:
        # (d+k)(d+1+k) <= d(d+1) binom(k+2,2), k>=0 and d>=1.
        error = ceil_div(2*d*(d+1)*upper_power(right, d-1)*SCALE**3, (SCALE-right)**3)
    else:
        # d+1+k <= (d+1)(k+1).
        error = ceil_div(2*(d+1)*upper_power(right, d)*SCALE**2, (SCALE-right)**2)
    return lower - error, upper + error


def verify_region(left, right, polynomial, derivative, expected):
    pending = [(left*SCALE//1000, right*SCALE//1000)]
    count = 0
    while pending:
        lo, hi = pending.pop()
        lower, upper = enclosure(lo, hi, polynomial, derivative)
        if (expected == 1 and lower > 0) or (expected == -1 and upper < 0):
            count += 1
            continue
        mid = (lo + hi)//2
        if mid == lo:
            raise ArithmeticError(f"Could not determine sign on [{lo}, {hi}] / {SCALE}")
        pending.extend([(lo, mid), (mid, hi)])
    return count


def main():
    coefficients_by_index = coefficients(CUTOFF)
    g = coefficients_by_index[1:]
    dg = [(n-1)*coefficients_by_index[n] for n in range(2, CUTOFF+1)]
    # Positive, decreasing across a zero, negative, increasing across a zero, positive.
    regions = [(0, 423, g, False, 1), (423, 424, dg, True, -1),
               (424, 943, g, False, -1), (943, 944, dg, True, 1),
               (944, 990, g, False, 1)]
    for lo, hi, poly, derivative, sign in regions:
        cells = verify_region(lo, hi, poly, derivative, sign)
        quantity = "derivative" if derivative else "value"
        print(f"[{lo}/1000, {hi}/1000]: {quantity} has sign {sign:+d} on {cells} closed cells")
    print("Exactly two simple zeros on [0, 99/100].")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exact rational bounds for the second logarithmic moment of the Fermat twist by −643.

Run with Python 3. The accompanying Lean files verify the coefficient formula,
the analytic reduction, and the bounds for a group of indices n, 4n, 16n, ...
This separate computation evaluates a lower bound for the sum over the groups.
"""

from fractions import Fraction
from math import isqrt

D = 643
CUTOFF = 4096
PRECISION = 2**64
SQUARINGS = 16
STEP = Fraction(17, 16)
SCALE_LOWER = Fraction(1, 534)
SCALE_UPPER = Fraction(1, 528)


def ceiling(a, b):
    return -(-a // b)


def exp_enclosure(x):
    """Return integer endpoints for PRECISION times exp(−x), for x ≥ 0."""
    divisor = 2**SQUARINGS
    assert 0 <= x < divisor
    # 1 − y ≤ exp(−y) ≤ 1/(1+y), followed by SQUARINGS outward-rounded squares.
    y = x / divisor
    lower = (PRECISION * (1-y)).__floor__()
    upper = (PRECISION / (1+y)).__ceil__()
    for _ in range(SQUARINGS):
        lower = lower*lower // PRECISION
        upper = ceiling(upper*upper, PRECISION)
    return lower, upper


def coefficients():
    """Evaluate the primary Eisenstein lattice formula from BSDFermatCubicCoefficients."""
    values = [0] * CUTOFF
    # Both coordinates of a²−ab+b² = n satisfy 3a², 3b² ≤ 4n.
    radius = isqrt(4*(CUTOFF-1)//3)
    for a in range(-radius, radius+1):
        if a % 3 != 1:
            continue
        for b in range(-radius, radius+1):
            n = a*a-a*b+b*b
            if b % 3 == 0 and n < CUTOFF:
                values[n] += a
    # Euler's criterion at the prime 643.
    for n, value in enumerate(values):
        residue = pow(n, (D-1)//2, D)
        assert residue in (0, 1, D-1)
        values[n] = value * (-1 if residue == D-1 else residue)
    return values


def lower_rectangle(i, left, values):
    """Bound a rectangle integral divided by log(STEP)², before multiplying by width."""
    right = left*STEP
    lower, _ = exp_enclosure(SCALE_UPPER*right)
    _, upper = exp_enclosure(SCALE_LOWER*left)
    lower_power = upper_power = PRECISION
    total = 0
    for n in range(1, CUTOFF):
        lower_power = lower_power*lower // PRECISION
        upper_power = ceiling(upper_power*upper, PRECISION)
        if n % 4:
            c = values[n]
            # The tower weight is in [J/2, J]. The signed log weight on
            # this rectangle uses i² on a positive term and (i+1)² on a loss.
            if c > 0:
                total += c*i*i*lower_power
            elif c < 0:
                total += 2*c*(i+1)**2*upper_power
    return Fraction(total, 2*PRECISION)


def main():
    # 3.14 < π < 3.15 and 5.19 < √27 < 5.2 enclose the scale 2π/(643√27).
    assert SCALE_LOWER*Fraction(26, 5)*D <= 2*Fraction(314, 100)
    assert 2*Fraction(315, 100) <= SCALE_UPPER*Fraction(519, 100)*D
    values = coefficients()
    i, t = 0, Fraction(1)
    head = Fraction(0)
    while t < 15000:
        head += lower_rectangle(i, t, values) * t*(STEP-1)
        t *= STEP
        i += 1
    # log(17/16) ≥ 1/17. Positivity of the signed head is checked before rescaling.
    assert head > 0
    head *= Fraction(1, 17)**2
    # |c(n)| ≤ 3n and J(x) ≤ exp(−x)/x². Sum all n ≥ CUTOFF by a geometric series.
    _, tail_exp = exp_enclosure(SCALE_LOWER*CUTOFF)
    index_tail = (3 * Fraction(tail_exp, PRECISION) * (1+1/SCALE_LOWER)
                  / (CUTOFF*SCALE_LOWER**2))
    # For t' ≥ t, log²(t') ≤ t'. Integrating t' exp(−κ n t') bounds the
    # remaining negative terms with n < CUTOFF. Summing all n ≥ 1 is an upper bound.
    _, tail_exp = exp_enclosure(SCALE_LOWER*t)
    q = Fraction(tail_exp, PRECISION)
    assert q < 1
    time_tail = 3*(t/SCALE_LOWER+1/SCALE_LOWER**2)*q/(1-q)
    certified_floor = (head-index_tail-time_tail).__floor__()
    assert certified_floor > 0
    print(f"{i} rectangles, initial indices below {CUTOFF}")
    print(f"Head ≥ {head.__floor__()}, index tail ≤ {index_tail.__ceil__()}, time tail ≤ {time_tail.__ceil__()}")
    print(f"Second logarithmic moment ≥ {certified_floor}")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Compare both level-92 theta formulas with PARI's elliptic coefficients."""

import argparse
from math import isqrt
import subprocess

from flint import fmpz_poly


def binary_theta(a, b, c, limit):
    # The four reduced forms satisfy x² + y² ≤ 2 Q(x,y).
    radius = isqrt(2 * limit)
    counts = [0] * (limit + 1)
    for y in range(-radius, radius + 1):
        for x in range(-radius, radius + 1):
            n = a * x * x + b * x * y + c * y * y
            if n <= limit:
                counts[n] += 1
    return fmpz_poly(counts)


def theta_numerators(limit):
    u = binary_theta(2, 1, 3, limit)
    v = binary_theta(1, 1, 6, limit)
    z = binary_theta(1, 0, 23, limit)
    w = u.inflate(2).truncate(limit + 1)
    u4 = u.inflate(4).truncate(limit + 1)
    v4 = v.inflate(4).truncate(limit + 1)

    def product(f, g):
        return f.mul_low(g, limit + 1)

    first = (product(u, u) - 4 * product(u4, u4)
            + product(u - 2 * u4, w - 3 * z)
            - product(v - 2 * v4, w))
    v2 = v.inflate(2).truncate(limit + 1)
    second = (product(u - w - v2 + u4, 2 * w - 3 * v4)
              + product(v - 2 * w + v4, -w - v2 + 3 * u4))
    return first, second, v2 + w, v2 - w


def check_differential(second, numerator, denominator, limit):
    # X = N/D. Cross multiplication keeps all coefficients integral, even
    # though the Laurent series X starts with q^(-2).
    def product(f, g):
        return f.mul_low(g, limit + 1)

    def logarithmic_derivative(f):
        return f.derivative().left_shift(1)

    wronskian = (product(logarithmic_derivative(numerator), denominator)
                 - product(numerator, logarithmic_derivative(denominator)))
    n2 = product(numerator, numerator)
    d2 = product(denominator, denominator)
    cubic = product(numerator, n2 - d2) + product(denominator, d2)
    lhs = product(wronskian, wronskian)
    rhs = product(product(second, second), product(denominator, cubic))
    if lhs != rhs:
        raise ValueError("The proposed elliptic differential identity fails")
    print(f"The integral theta differential identity agrees in degrees 0 through {limit}.")


def check(limit, gp):
    # ellan computes the coefficients directly from the elliptic curve.
    program = f"E=ellinit([0,0,0,-1,1]);print(ellan(E,{limit}));quit\n"
    result = subprocess.run([gp, "-fq", "-s", "256M"], input=program, text=True,
                            capture_output=True, check=True)
    output = result.stdout.strip()
    if not (output.startswith("[") and output.endswith("]")):
        raise ValueError(f"Unexpected PARI output: {result.stderr[:200]}")
    elliptic = [0] + list(map(int, output[1:-1].split(",")))
    if len(elliptic) != limit + 1:
        raise ValueError("The elliptic coefficient list is incomplete")
    first, second, numerator, denominator = theta_numerators(limit)
    check_differential(second, numerator, denominator, limit)
    for n, a_n in enumerate(elliptic):
        if first[n] != 4 * a_n or second[n] != 2 * a_n:
            raise ValueError(f"Mismatch at {n}: first {first[n]}/4, second {second[n]}/2, elliptic {a_n}")
    print(f"Both formulas match all coefficients from 0 through {limit} for y²=x³−x+1.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=100000)
    parser.add_argument("--gp", default="gp")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("the limit must be positive")
    check(args.limit, args.gp)

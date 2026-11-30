"""Replay the 440 full partition leaves using only Python integer arithmetic.

Endpoints are multiples of 2^-768. Every operation rounds outwards. Run
python fixed_outer.py from any directory with Python 3.10 or later.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import factorial, isqrt
from pathlib import Path
import json


SCALE = 1 << 768


@dataclass(frozen=True, slots=True)
class Interval:
    lo: int
    hi: int

    @staticmethod
    def of(value):
        if isinstance(value, Interval):
            return value
        q = Fraction(value) * SCALE
        return Interval(q.numerator // q.denominator, -(-q.numerator // q.denominator))

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        other = Interval.of(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-Interval.of(other))

    def __rsub__(self, other):
        return Interval.of(other) + (-self)

    def __mul__(self, other):
        other = Interval.of(other)
        corners = (self.lo * other.lo, self.lo * other.hi,
                   self.hi * other.lo, self.hi * other.hi)
        return Interval(min(corners) // SCALE, -(-max(corners) // SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = Interval.of(other)
        if other.lo <= 0 <= other.hi:
            raise ArithmeticError("division by interval containing zero")
        return self * Interval(SCALE**2 // other.hi, -(-SCALE**2 // other.lo))

    def sqrt(self):
        if self.lo < 0:
            raise ArithmeticError("negative square root")
        lower = isqrt(self.lo * SCALE)
        high_squared = self.hi * SCALE
        upper = isqrt(high_squared)
        return Interval(lower, upper + (upper * upper < high_squared))

    def widen(self, radius):
        r = Interval.of(radius).hi
        return Interval(self.lo - r, self.hi + r)


I = Interval.of
PI = Interval(I("3.14159265358979323846").lo, I("3.14159265358979323847").hi)
ROOT_PI = PI.sqrt()
HALF = I(Fraction(1, 2))
TOLERANCE = Fraction(-3, 10**7)
GAMMA = Fraction(2484195, 10**7)


def atan_small(x):
    term = x
    total = I(0)
    for k in range(40):
        total += term / (2*k + 1)
        term *= -(x*x)
    return total


def angle(a, ratio):
    # Use exact rational comparisons on the squared aspect for range reduction.
    inverse = ratio > 1
    u = I(1)/a if inverse else a
    u_squared = 1/ratio if inverse else ratio
    if u_squared <= Fraction(1, 4):
        result = atan_small(u)
    else:
        result = PI/4 - atan_small((1-u)/(1+u))
    return PI/2-result if inverse else result


def gaussian_poly(x):
    # x * (-x^2)^k / k!, followed by division by 2k+1.
    term = x
    total = I(0)
    step = -(x*x)
    for k in range(60):
        total += term / (2*k+1)
        term = term * step / (k+1)
    return total


def exp_negative(u):
    # expPoly_error with n=20 and 0 <= u <= 1.
    if u.lo < 0 or u.hi > SCALE:
        raise ValueError("exponential argument outside certified interval")
    term = I(1)
    total = I(0)
    for k in range(20):
        total += term
        term = term * (-u) / (k+1)
    return total.widen(Fraction(1, factorial(20)))


def joint(b, z):
    if not (0 < b <= 1 and (1-b)/b <= 225 and z*z/b <= 9 and abs(z) <= 3):
        raise ValueError("argument outside the joint approximation theorem")
    ratio = (1-b)/b
    a = I(ratio).sqrt()
    zz = I(z)
    q = HALF + gaussian_poly(-zz)/ROOT_PI
    phase = angle(a, ratio)
    coefficient = -(zz*zz)
    moment = a
    power = I(1)
    base = 1+a*a
    for k in range(1, 60):
        phase += coefficient*moment
        power *= base
        moment = (a*power + 2*k*moment)/(2*k+1)
        coefficient = coefficient * (-(zz*zz)) / (k+1)
    prob = (q-phase/PI).widen(Fraction(2, 10**22))
    # |az| <= 3 follows from z^2/b <= 9 and a^2=(1-b)/b.
    tail = HALF + gaussian_poly(-(a*zz)).widen(Fraction(1, 10**22))/ROOT_PI
    dz = -2*exp_negative(zz*zz)*tail/ROOT_PI
    return prob, dz


def unit_log(x):
    # log(x)=2*atanh((x-1)/(x+1)). On [1,2], the remaining absolute
    # tail is <= 2*(1/3)^81 / (81*(1-1/9)) < 10^-38.
    if x.lo < SCALE or x.hi > 2*SCALE:
        raise ValueError("logarithm argument outside [1,2]")
    u = (x-1)/(x+1)
    term = u
    total = I(0)
    for k in range(40):
        total += term/(2*k+1)
        term *= u*u
    return (2*total).widen(Fraction(1, 10**38))


LOG2 = unit_log(I(2))


def log_endpoint(m):
    if m <= 0:
        raise ValueError("logarithm requires a positive lower endpoint")
    e = m.bit_length() - SCALE.bit_length()
    normalization = Fraction(2) ** e
    return unit_log(I(Fraction(m, SCALE)/normalization)) + e*LOG2


def log(x):
    return Interval(log_endpoint(x.lo).lo, log_endpoint(x.hi).hi)


@lru_cache(maxsize=None)
def tangent(b, weight, x):
    p, dp = joint(b, GAMMA+x)
    v = I(x)
    w = I(weight)
    slope = -4*v + 2*w*dp/p
    return -2*v*v + 2*w*log(p) + slope*slope/8


def replay(node, l, u):
    if "split" in node:
        m = (l+u)/2
        nl, vl = replay(node["split"]["left"], l, m)
        nr, vr = replay(node["split"]["right"], m, u)
        return nl+nr, max(vl, vr)
    x, y = (Fraction(-node["box"][key], 8192) for key in ("a", "b"))
    entropy = -I(u)*log(I(u)) - I(1-u)*log(I(1-u))
    bound = 2*LOG2 + 2*entropy + tangent(u,l,x) + tangent(1-l,1-u,y)
    upper = Fraction(bound.hi, SCALE)
    if upper >= TOLERANCE:
        raise ArithmeticError(f"outer comparison failed on [{l}, {u}]")
    return 1, upper


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("partitions.json").read_text())
    count, worst = replay(data["full"], Fraction(1,1000), Fraction(49,100))
    if count != 440:
        raise ValueError(f"unexpected leaf count {count}")
    print(f"PASS: {count} leaves, largest upper endpoint approximately {float(worst):.12g}")

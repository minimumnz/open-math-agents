"""Enclose the full Mordell–Weil regulator and the smallest two-point regulator.

The four points, full rational rank and half-Mellin bounds are those of
BSDFermatRankJump.lean and check-bsd-fermat-jump.py. Run the accompanying
GP check for the saturation witnesses. Requires python-flint.
"""
from fractions import Fraction
from itertools import combinations
from math import gcd
from flint import arb, arb_mat, ctx

ctx.prec = 512
D = 4740013
POINTS = [
    (Fraction(1199223289, 1521), Fraction(2448981833178421, 59319)),
    (Fraction(-4724752748, 729), Fraction(744765573416156, 19683)),
    (Fraction(-28155999540884, 2480625), Fraction(60738254427650307164, 3906984375)),
    (Fraction(213469196742436, 1896129), Fraction(3120771521216801015828, 2610969633)),
]


def height(point, steps=36):
    """Full x-height normalization, as in the formal-conjectures regulator."""
    u = point[0] / (4 * D)
    a, b = u.as_integer_ratio()
    size = max(abs(a), b)
    estimate = arb(size).log()
    x, y = arb(a) / size, arb(b) / size
    modulus = 3 ** (steps + 1)
    a, b = a % modulus, b % modulus
    for j in range(1, steps + 1):
        f, g = x * (x**3 - 2*y**3), y * (4*x**3 + y**3)
        norm = abs(f).max(abs(g))
        assert norm > 0
        m, n = a * (a**3 - 2*b**3) % modulus, b * (4*a**3 + b**3) % modulus
        divisor = gcd(gcd(m, n), 3)
        assert (m % 3 or n % 3) or (m % 9 or n % 9)
        estimate += (norm / divisor).log() / 4**j
        x, y = f / norm, g / norm
        modulus //= divisor
        a, b = m // divisor, n // divisor
    # For a primitive rational pair the gcd divides 3. On the real unit
    # square boundary 1/2 <= max(|F|,|G|) <= 5. Sum the geometric tail.
    error = arb(6).log() / (3 * 4**steps)
    return estimate + arb(0, error.upper())


def add(p, q):
    x, y = p
    z, w = q
    slope = (w-y)/(z-x)
    new_x = slope**2-x-z
    return new_x, slope*(x-new_x)-y


def minor(matrix, rows, cols):
    return arb_mat([[matrix[i, j] for j in cols] for i in rows]).det()


assert all(y*y == x**3 + 16*D**3 for x, y in POINTS)
diag = list(map(height, POINTS))
gram = arb_mat(4, 4)
for i, h in enumerate(diag):
    gram[i, i] = h
pairs = list(combinations(range(4), 2))
for i, j in pairs:
    gram[i, j] = gram[j, i] = (height(add(POINTS[i], POINTS[j]))-diag[i]-diag[j])/2
regulator = gram.det()
minimum_height = (arb(D)/5).log()/4 - arb(6).log()/3
# Pairwise disjoint open 4-balls of radius sqrt(minimum_height)/2 in
# the full lattice bound its covolume from below.
index_upper = 32*regulator.sqrt() / (arb.pi()**2*minimum_height**2)
assert index_upper < 64
print("Index upper bound", index_upper.str(13))
print("Regulator of exhibited basis", regulator.str(19))

wedge = arb_mat([[minor(gram, a, b) for b in pairs] for a in pairs])
shift = arb_mat([[wedge[i, j]-(65 if i == j else 0) for j in range(6)] for i in range(6)])
assert all(minor(shift, range(k), range(k)) > 0 for k in range(1, 7))
assert all(wedge[0, 0] < wedge[i, i] for i in range(1, 6))
assert wedge[0, 0] < 130
print("Least rank-two regulator", wedge[0, 0].str(18))

third, half = arb(1)/3, arb(1)/2
beta = third.gamma()*half.gamma()/(third+half).gamma()
period = 2*beta/(arb(4)**third*arb(D).sqrt())
assert period > arb("0.00243")
print("Minimal real period", period.str(18))
# These input intervals are wider than the directed replay in the preceding checkpoint.
m2 = arb(0, arb("2e-11").upper())
m4 = arb("11694.16759861") + arb(0, arb("7.2e-9").upper())
scale = 2*arb.pi()/(arb(27).sqrt()*D)
factor = ((scale.log()+arb.const_euler())**2-arb.pi()**2/6)/2
coefficient = m4/12 + factor*m2
ratio = coefficient/(period*16*regulator)
assert ratio > arb("0.99999999999") and ratio < arb("1.00000000001")
print("L^(4)(1)/(4! * period * Tamagawa product * regulator)", ratio.str(17))
# For every two independent rational points, |m * L''(1)/(2*period)|
# lies below their regulator for all positive integers m up to this limit.
limit = 14_000_000_000
assert limit * m2.abs_upper()/period < wedge[0, 0]
print("Rank-two denominator exclusion through", limit)

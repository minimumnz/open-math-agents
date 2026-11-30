"""Finite arithmetic for the eventual three-prime theorem in three-primes.md."""
from fractions import Fraction


def normalize(value):
    power = 1
    while 11 * power <= value:
        power *= 11
    return Fraction(value, power)


residues = sorted(normalize(3**i * 5**h) for i in range(64) for h in range(3))
assert len(set(residues)) == 192
circle = residues + [11 * x for x in residues]
counts = [
    sum(x < 2 * left for x in circle[i + 1 : i + 193])
    for i, left in enumerate(residues)
]
assert min(counts) == 53

block_base = 3**64 * 11**30
assert 11**30 > 5 * 3**64
assert block_base < 15**53
assert 275 * 15**106 * block_base**230 < 15**(106 * 115)
print("Minimum per block:", min(counts))
print("Size bound holds for t >= 115, hence for m >= 12085.")

"""Compare direct integer trajectories to exact finite residue-cylinder counts."""
from collections import Counter
from fractions import Fraction
from itertools import product


def step(x, y):
    z = x + y
    exponent = 0
    while z % 3 == 0:
        z //= 3
        exponent += 1
    return y, z, exponent


def block(x, y):
    u, v, exponent = step(x, y)
    delayed = exponent == 0
    if delayed:
        u, v, exponent = step(u, v)
    assert exponent > 0
    return u, v, (delayed, exponent)


def words_of_cost(cost):
    if cost == 0:
        yield ()
    for k in range(1, cost + 1):
        for tail in words_of_cost(cost - k):
            for delayed in (False, True):
                yield ((delayed, k),) + tail


def check_unit_words(cost):
    modulus = 3 ** (cost + 1)
    units = [x for x in range(1, modulus + 1) if x % 3]
    rows = Counter()
    columns = Counter()
    for x, y in product(units, repeat=2):
        u, v = x, y
        total = 0
        word = []
        while total < cost:
            u, v, letter = block(u, v)
            total += letter[1]
            word.append(letter)
        if total == cost:
            rows[x, tuple(word)] += 1
            columns[y, tuple(word)] += 1
    for word in words_of_cost(cost):
        for a in units:
            assert rows[a, word] == columns[a, word] == 2
    print("unit exponents totaling", cost, "verified on", len(units) ** 2, "pairs")


def check_arbitrary_starts(cost):
    modulus = 3 ** (cost + 1)
    observed = Counter()
    for x, y in product(range(1, modulus + 1), repeat=2):
        u, v, e = step(x, y)
        u, v, f = step(u, v)
        total = e + f
        word = []
        while total < cost:
            u, v, letter = block(u, v)
            total += letter[1]
            word.append(letter)
        if total == cost:
            observed[e, f, tuple(word)] += 1
    expected = {(e, f, w): 4 * 3 ** cost
                for e in range(cost + 1) for f in range(cost - e + 1)
                for w in words_of_cost(cost - e - f)}
    assert dict(observed) == expected
    print("unrestricted total exponent", cost, "verified on", modulus ** 2, "pairs")


if __name__ == "__main__":
    for exponent in range(6):
        check_unit_words(exponent)
        check_arbitrary_starts(exponent)
    contraction = Fraction(53, 56)
    alpha = Fraction(39, 40)
    assert contraction / alpha == Fraction(265, 273)
    assert Fraction(15, 4) <= contraction * 4
    assert Fraction(53, 8) == contraction * 7
    for base in (alpha, contraction / alpha, Fraction(32, 81), Fraction(1, 81)):
        assert base ** 400 < Fraction(1, 3 ** 8)
    print("All numerical comparisons certified with exact rational arithmetic.")

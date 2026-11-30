"""Independent finite residue and forward-orbit checks for polynomial seed families."""
from collections import Counter

# Coefficients in ascending powers of the parameter.
FAMILIES = {
    "consecutive": ((0, 1), (1, 1)),
    "common factor n": ((0, 1), (0, 0, 1)),
    "critical at zero": ((1,), (1, 0, 0, 1)),
    "always divisible by three": ((3, 3), (6, 0, 3)),
    "negative coefficients": ((2, -1, 1), (3, 1)),
    "constant W divisible by nine": ((1, 1), (10, 1)),
    "repeated critical factors": ((1, 0, 0, 1), (1, 0, 0, 0, 0, 0, 1)),
}


def evaluate(coefficients, n):
    value = 0
    for coefficient in reversed(coefficients):
        value = value * n + coefficient
    return value


def wronskian(p, q):
    coefficients = [0] * (len(p) + len(q) - 2)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            if i != j:
                coefficients[i + j - 1] += a * b * (j - i)
    while coefficients and not coefficients[-1]:
        coefficients.pop()
    return coefficients


def order3(a):
    assert a
    e = 0
    while a % 3 == 0:
        a //= 3
        e += 1
    return e


def check_residues(p, q, k):
    M = 3**k
    w = wronskian(p, q)
    degree = len(w) - 1
    r = 1 + order3(w[-1])
    units = [u for u in range(M) if u % 3]
    assert len(units) * 3 == 2 * M
    values = [(evaluate(p, n) % M, evaluate(q, n) % M, evaluate(w, n)) for n in range(M)]
    for h in range(1, k + 1):
        critical = [n for n, (_, _, value) in enumerate(values) if value % (3**h) == 0]
        if degree > 0 and h >= r:
            exponent = (h - r) // degree
            assert len({n % (3**exponent) for n in critical}) <= degree
        elif degree == 0 and h >= r:
            assert not critical
        fibers = Counter((u * x % M, u * y % M)
                         for x, y, value in values if value % (3**h)
                         for u in units)
        assert sum(fibers.values()) == (M - len(critical)) * len(units)
        assert max(fibers.values(), default=0) <= 3**(3*h)


def descent(x, y, bound, steps):
    initial = (4*x + 7*y)**400
    for _ in range(steps):
        z = x + y
        while z % 3 == 0:
            z //= 3
        x, y = y, z
        if bound * (4*x + 7*y)**400 < initial:
            return True
    return False


def main():
    bound = 3**8
    steps = 4  # 2 + 2 floor(log_3(bound)/8)
    for name, (p, q) in FAMILIES.items():
        for k in range(1, 6):
            check_residues(p, q, k)
        passed = sum(descent(evaluate(p, n), evaluate(q, n), bound, steps)
                     for n in range(1, bound + 1))
        print(f"{name}: finite-fiber checks passed; {passed}/{bound} descend within {steps} steps")
    unit_parameters = [n for n in range(1, bound + 1) if n % 3]
    assert all(not descent(n, n, bound, steps) for n in unit_parameters)
    print(f"constant-direction control: all {len(unit_parameters)} unit seeds (n,n) fail descent")


if __name__ == "__main__":
    main()

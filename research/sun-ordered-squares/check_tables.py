"""Count ordered tuples directly and compare with the two public OEIS tables."""
import argparse
from math import isqrt
from pathlib import Path


def read_table(path):
    rows = []
    for line in path.read_text().splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        index, value = map(int, line.split())
        if index != len(rows) + 1:
            raise ValueError(f"{path}: expected index {len(rows) + 1}, got {index}")
        rows.append(value)
    if not rows:
        raise ValueError(f"{path}: empty table")
    return rows


def enumerate_counts(bound):
    powers_of_two = [0] * (bound + 1)
    all_multipliers = [0] * (bound + 1)
    k1 = set()
    for d in range(1, isqrt(bound) + 1):
        for y in range(isqrt(bound // (d * d)) + 1):
            for x in range(y + 1):
                base = d * d * (1 + x * x + y * y)
                if base + y * y > bound:
                    break
                for z in range(y, isqrt(bound - base) + 1):
                    n = base + z * z
                    all_multipliers[n] += 1
                    if d & (d - 1) == 0:
                        powers_of_two[n] += 1
                    if d == 2:
                        k1.add(n)
    return powers_of_two, all_multipliers, k1


def summatory(bound):
    """Sum over z by interval length for each admissible (d,x,y)."""
    power = arbitrary = 0
    for d in range(1, isqrt(bound) + 1):
        dd = d * d
        subtotal = 0
        for y in range(isqrt((bound - dd) // (dd + 1)) + 1):
            remainder = bound - dd * (1 + y * y)
            largest_x = min(y, isqrt((remainder - y * y) // dd))
            for x in range(largest_x + 1):
                subtotal += isqrt(remainder - dd * x * x) - y + 1
        arbitrary += subtotal
        if d & (d - 1) == 0:
            power += subtotal
    return power, arbitrary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a275656", type=Path)
    parser.add_argument("a275648", type=Path)
    parser.add_argument("--sums", type=int, nargs="*", default=[], metavar="X",
                        help="also compute both exact summatory counts at each positive X")
    args = parser.parse_args()
    if any(bound < 1 for bound in args.sums):
        parser.error("summation bounds must be positive")
    tables = [read_table(path) for path in (args.a275656, args.a275648)]
    power, arbitrary, k1 = enumerate_counts(max(map(len, tables)))
    for name, computed, table in zip(("A275656", "A275648"), (power, arbitrary), tables):
        for n, expected in enumerate(table, start=1):
            if computed[n] != expected:
                raise ValueError(f"{name}({n}): expected {expected}, got {computed[n]}")
        print(f"{name}: {len(table)} terms agree, sum {sum(table)}")
    print("k=1 exceptions at n=1 mod 4:", *[n for n in range(1, len(power), 4) if n not in k1])

    for bound in args.sums:
        print(f"X={bound}, sums (A275656, A275648):", *summatory(bound))


if __name__ == "__main__":
    main()

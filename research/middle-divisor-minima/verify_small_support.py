"""Verify the finite part of the three-prime theorem using exact integer arithmetic."""
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).parent
LEAN_THRESHOLD = 12085


def middle_count(n):
    """Count each integer divisor and its complementary divisor once."""
    count = 0
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            q = n // d
            count += n <= 2 * d * d and d * d < 2 * n
            if q != d:
                count += n <= 2 * q * q and q * q < 2 * n
    return count


def divisors_at_most(e, f, x):
    """Count the triples with 3^i 5^h 11^j <= x, i <= e, h <= 2, j <= f."""
    total = 0
    top_power = 11**f
    for five in (1, 5, 25):
        j = f
        value = five * top_power
        for _ in range(e + 1):
            while value > x and j > 0:
                value //= 11
                j -= 1
            if value > x:
                break
            total += j + 1
            value *= 3
    return total


def verify():
    first = {}
    for n in range(1, 1226, 2):
        first.setdefault(middle_count(n), n)
    assert [first[m] for m in (1, 2, 3)] == [1, 15, 1225]

    terms = dict(tuple(map(int, row.split())) for row in (ROOT / "terms.tsv").read_text().splitlines())
    for m in range(4, 31):
        n = terms[m]
        assert n % 2 and middle_count(n) == m
        if m != 5:
            assert n < 15 ** (m - 1)
    # Both exponents of a two-prime candidate for m=5 must be at least four.
    # The next possible product of distinct odd primes after 15 is at least 21.
    assert terms[5] == 99225 < 21**4
    assert 3**4 * 5**4 <= terms[5] < min(3**5 * 5**4, 3**4 * 5**5)
    assert middle_count(3**4 * 5**4) == 1

    covered = set(range(4, 31))
    rows = (ROOT / "three-prime-intervals.tsv").read_text().splitlines()
    for row in rows:
        first_count, e, f, last_count = map(int, row.split())
        assert e >= 0 and e % 2 == 0 and f >= 0 and first_count >= 3
        assert (first_count - last_count) % 2 == 0
        assert (first_count + f) % 2 == 1
        n = 25 * 3**e * 11**f
        assert n < 15 ** (first_count - 1)
        # n is odd, so neither interval endpoint is an integer.
        lower = isqrt(n // 2)
        upper = isqrt(2 * n - 1)
        assert divisors_at_most(e, f, upper) - divisors_at_most(e, f, lower) == last_count
        covered.update(range(first_count, last_count + 1, 2))
    assert set(range(4, LEAN_THRESHOLD)) <= covered
    print(f"Verified {len(rows)} intervals and all indices 4 through {LEAN_THRESHOLD - 1}.")
    print("The initial minima are 1, 15, and 1225.")


if __name__ == "__main__":
    verify()

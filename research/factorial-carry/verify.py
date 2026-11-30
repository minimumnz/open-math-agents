"""Compare the compressed recurrence to the greedy rule on full factorial digits."""
from math import factorial, isqrt


def triangular(b):
    return b * (b + 1) // 2


def root(x):
    return (isqrt(8 * x + 1) - 1) // 2


def stage(j, remainder):
    cost = count = depth = 0
    while remainder:
        depth += 1
        b = root(remainder)
        remainder -= triangular(b)
        cost += depth * b
        count += b
    assert triangular(depth) + cost <= j
    h = root(j - cost)
    return j - cost - triangular(h), h + count


def successor(last, total, places):
    """Least admissible integer > last by its highest differing digit."""
    # places[i] = i!, for i >= 1. The last place is above last and total.
    high = 1
    while places[high] <= max(last, total):
        high += 1
    prefix_fits = True
    best = None
    for i in range(high, 0, -1):
        p = places[i]
        digit = last // p % (i + 1)
        cap = i - total // p % (i + 1)
        if prefix_fits and digit < cap:
            best = last // p * p + p
        prefix_fits = prefix_fits and digit <= cap
    assert best is not None
    return best


def main():
    limit = 500
    places = [factorial(i) for i in range(limit + 4)]
    last = total = index = r = compressed_n = 0
    hits = []
    for j in range(1, limit + 1):
        first = successor(last, total, places)
        assert first == places[j]
        while True:
            term = successor(last, total, places)
            if term >= places[j + 1]:
                break
            assert term % places[j - 1] == 0
            last = term
            total += term
            index += 1
        r, count = stage(j, r)
        compressed_n += count
        assert index == compressed_n
        assert total + r * places[j] + 1 == places[j + 1]
        if not r:
            hits.append(index)
    print(f"{limit} stages, {index} greedy terms; every stage agrees.")
    print("Hit indices:", hits)


if __name__ == "__main__":
    main()

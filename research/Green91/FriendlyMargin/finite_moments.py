"""Exact moments for the number of friendly oriented bisections in G(2k, 1/2)."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb


@cache
def paired_count(vertices):
    """A vertex has a cut color and two remaining integer degree requirements."""
    if not vertices:
        return 1
    n = len(vertices)
    if any(max(a, b) >= n for _, a, b in vertices):
        return 0
    if all(max(a, b) <= 0 for _, a, b in vertices):
        return 1 << comb(n, 2)

    color, first, second = vertices[-1]
    classes = list(Counter(vertices[:-1]).items())
    total = 0
    for counts in product(*(range(size + 1) for _, size in classes)):
        if sum(counts) < first:
            continue
        switched = sum(m if c == color else size - m
                       for ((c, _, _), size), m in zip(classes, counts))
        if switched < second:
            continue
        weight = 1
        smaller = []
        for ((c, a, b), size), m in zip(classes, counts):
            weight *= comb(size, m)
            for edge, copies in ((1, m), (0, size - m)):
                switched_edge = edge if c == color else 1 - edge
                smaller.extend([(c, max(0, a - edge), max(0, b - switched_edge))] * copies)
        total += weight * paired_count(tuple(sorted(smaller)))
    return total


def moments(k, margin):
    n = 2 * k
    threshold = max(0, k + margin)
    scale = Fraction(comb(n, k), 1 << comb(n, 2))
    rows = []
    for overlap in range(k + 1):
        cut_size = 2 * (k - overlap)
        vertices = tuple((int(i >= n - cut_size), threshold, threshold) for i in range(n))
        rows.append(paired_count(vertices))
    return scale * rows[-1], scale * sum(comb(k, i)**2 * count for i, count in enumerate(rows))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("half_order", type=int)
    parser.add_argument("margin", type=int)
    args = parser.parse_args()
    if args.half_order < 0:
        parser.error("half_order must be nonnegative")
    first, second = moments(args.half_order, args.margin)
    print(f"E[X] = {first}\nE[X²] = {second}")

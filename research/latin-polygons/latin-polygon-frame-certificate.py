"""Finite corner classification for the A288249 area bound, using only integers."""
from collections import Counter
from functools import cache
from itertools import product


def determinant(p, q, r):
    return ((q[0] - p[0]) * (r[1] - p[1])
            - (q[1] - p[1]) * (r[0] - p[0]))


def corner_options(a, d):
    # Vertical and horizontal rail ends, measured inward from this corner.
    yield (a, d, a, d)
    for b in range(2, (6 if a == 0 else 3) + 1):
        for c in range(2, (6 if d == 0 else 3) + 1):
            yield (a, b, c, d)


def first_unused(offsets):
    return next(k for k in range(2, 5) if k not in offsets)


@cache
def local_cost(corner, inner):
    a, b, c, d = corner
    if (a, b) == (c, d):
        return 2 * int(a == d == 0)
    points = [(a, b), inner, (c, d)]
    supports = [(p, q) for p in points for q in points
                if p[0] < q[0] and p[1] > q[1]
                and all(determinant(p, q, r) >= 0 for r in points)]
    total = 0
    for x in range(1, c + 1):
        for y in range(1, b + 1):
            sides = [determinant(p, q, (x, y)) for p, q in supports]
            if any(v < 0 for v in sides):
                total += 2
            elif 0 in sides and (x, y) not in ((a, b), (c, d)):
                if x < inner[0] or y < inner[1]:
                    total += 1
    return total


def classify():
    frames = 0
    possible = Counter()
    minimum_heights = {}
    equality = set()
    for a0, a1, d0, d3 in product((0, 1), repeat=4):
        orientations = [(a0, d0), (a1, 1 - d0),
                        (1 - a1, 1 - d3), (1 - a0, d3)]
        for corners in product(*(corner_options(*pair) for pair in orientations)):
            frames += 1
            sw, se, ne, nw = corners
            if d0 == 1-d3 and sw[2] + se[2] == ne[2] + nw[2]:
                continue  # Parallel horizontal rails.
            if a0 == 1-a1 and sw[1] + nw[1] == se[1] + ne[1]:
                continue  # Parallel vertical rails.
            offsets = [[t[i] for t in pair if t[i] >= 2] for pair, i in
                       [((sw, nw), 2), ((se, ne), 2), ((sw, se), 1), ((nw, ne), 1)]]
            if any(len(set(side)) != len(side) for side in offsets):
                continue
            if not any(offsets):
                continue  # Four shared rail ends leave a closed quadrilateral.
            lft, rgt, bot, top = map(first_unused, offsets)
            inner = [(lft, bot), (rgt, bot), (rgt, top), (lft, top)]
            cost = sum(local_cost(t, k) for t, k in zip(corners, inner))
            if cost > 5:
                continue
            heights = [determinant((a, b), (c, d), k)
                       for (a, b, c, d), k in zip(corners, inner)
                       if (a, b) != (c, d)]
            height = min(heights)
            assert height > 0 and cost + height - 1 >= 5
            if cost + height - 1 == 5:
                equality.add(corners)
            if cost > 4:
                continue
            possible[cost] += 1
            minimum_heights[cost] = min(minimum_heights.get(cost, height), height)
    assert frames == 251842
    assert possible == {1: 4, 2: 24, 3: 40, 4: 140}
    assert minimum_heights == {1: 8, 2: 5, 3: 3, 4: 3}
    unique = ((1, 2, 2, 1), (1, 0, 1, 0), (0, 2, 2, 0), (0, 1, 0, 1))
    # Reflecting the square horizontally/vertically permutes corner positions
    # while preserving the coordinates measured inward from each corner.
    permutations = [(0,1,2,3), (1,0,3,2), (3,2,1,0), (2,3,0,1)]
    assert equality == {tuple(unique[i] for i in rot) for rot in permutations}
    print("Equality requires precisely one frame, up to reflection.")
    print(f"{frames} frames checked. For each preliminary defect:")
    for cost in sorted(possible):
        print(f"{cost}: {possible[cost]} frames, minimum triangle determinant {minimum_heights[cost]}")


if __name__ == "__main__":
    classify()

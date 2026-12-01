"""Cross-check success and failure of small joint SAT instances by explicit extension."""
from itertools import combinations
import sys
from joint_extension import check


def recurse(n, family, targets, feasible):
    if n == 6:
        feasible.add(targets)
        return
    possible = [(*p,n) for p in combinations(range(n),2)]
    # The new minimum degree cannot exceed the average degree after extension.
    for degree in range(3 * len(family) // (n-2) + 1):
        for extra in combinations(possible, degree):
            child = family.union(extra)
            if any(sum(x in e for e in child) < degree for x in range(n)):
                continue
            if any(all((*p,n) in child for p in combinations(t,2)) for t in family):
                continue
            recurse(n+1, child, (*targets,len(child)), feasible)


if __name__ == '__main__':
    base = frozenset({(0,1,2)})
    feasible = set()
    recurse(3, base, (), feasible)
    tested = 0
    for four in range(1,5):
        for five in range(four,11):
            for six in range(five,21):
                actual = check(sys.argv[1],3,base,[four,five,six])
                if (actual is not None) != ((four,five,six) in feasible):
                    raise ValueError((four,five,six,actual))
                tested += 1
    print(tested, 'target sequences checked,', len(feasible), 'feasible')

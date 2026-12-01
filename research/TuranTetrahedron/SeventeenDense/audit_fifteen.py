"""Validate fifteen-vertex representatives and count their maximum-size deletions."""
import gzip
import json
import sys
from collections import Counter
from pathlib import Path

def analyze(path):
    with (gzip.open(path, 'rt') if path.suffix == '.gz' else path.open()) as src:
        families = json.load(src)
    profile = Counter()
    for idx, family in enumerate(families):
        links = [[0] * 15 for _ in range(15)]
        degree = [0] * 15
        if len(family) != 273:
            raise ValueError((idx, 'wrong size'))
        for a, b, c in family:
            if not (0 <= a < b < c < 15) or links[a][b] & (1 << c):
                raise ValueError((idx, 'invalid or duplicate edge', a, b, c))
            links[a][b] |= 1 << c
            links[b][c] |= 1 << a
            links[a][c] |= 1 << b
            for v in (a, b, c):
                degree[v] += 1
        if any(links[a][b] & links[b][c] & links[a][c] for a,b,c in family):
            raise ValueError((idx, 'tetrahedron'))
        low = min(degree)
        profile[273-low,degree.count(low)] += 1
    print('maximum deletion, multiplicity, number of representatives')
    for key, count in sorted(profile.items()):
        print(*key, count)
    print('total', len(families))

if __name__ == '__main__':
    analyze(Path(sys.argv[1]))

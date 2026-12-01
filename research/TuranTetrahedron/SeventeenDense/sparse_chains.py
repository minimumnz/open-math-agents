"""Test 273→335→406 minimum-degree extensions from a fifteen-vertex catalogue."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
from itertools import chain
import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'FiniteEnumeration'))
from enumerate import extensions, require, valid

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('catalogue', type=Path)
    parser.add_argument('solver', type=Path)
    parser.add_argument('maximum_deletion', type=int, choices=(219, 220))
    parser.add_argument('--workers', type=int, default=1)
    args = parser.parse_args()
    solver = str(args.solver.resolve())
    with gzip.open(args.catalogue, 'rt') as stream:
        rows = json.load(stream)
    def selected():
        for row in rows:
            degree = Counter(chain.from_iterable(row))
            if 273 - min(degree[v] for v in range(15)) == args.maximum_deletion:
                yield row
    def test(row):
        base = frozenset(map(tuple, row))
        intermediate = final = 0
        for parent in extensions(solver, 15, base, 335):
            intermediate += 1
            for child in extensions(solver, 16, parent, 406):
                require(len(child) == 406 and valid(17, child), 'invalid candidate')
                final += 1
                print('406-edge witness', json.dumps(sorted(child)), flush=True)
        return intermediate, final
    intermediate = final = tested = 0
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for tested, (first, second) in enumerate(pool.map(test, selected()), 1):
            intermediate += first
            final += second
            if tested % 250 == 0:
                print(args.maximum_deletion, tested, intermediate, final, flush=True)
    print('done', args.maximum_deletion, tested, intermediate, final, flush=True)

if __name__ == '__main__':
    main()

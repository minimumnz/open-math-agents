"""Check successive minimum-degree extensions in one SAT instance."""
import argparse
import gzip
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from pathlib import Path


class Formula:
    def __init__(self):
        self.count = 0
        self.clauses = []

    def fresh(self):
        self.count += 1
        return self.count

    def at_most(self, literals, bound):
        """A prefix reaching a threshold forces its unary counter variable true."""
        if bound < 0:
            self.clauses.append([])
            return
        if bound >= len(literals):
            return
        row = []
        for literal in literals:
            if len(row) > bound:
                self.clauses.append([-row[bound]])
            new = [self.fresh() for _ in range(min(len(row) + 1, bound + 1))]
            self.clauses.append([-literal, new[0]])
            for j, old in enumerate(row):
                self.clauses.append([-old, new[j]])
                if j + 1 < len(new):
                    self.clauses.append([-literal, -old, new[j+1]])
            row = new
        self.clauses.append([-row[bound]])

    def at_least(self, literals, bound):
        self.at_most([-x for x in literals], len(literals) - bound)

    def exact(self, literals, bound):
        self.at_least(literals, bound)
        self.at_most(literals, bound)

    def dimacs(self):
        lines = [f'p cnf {self.count} {len(self.clauses)}']
        lines.extend(' '.join(map(str, [*clause, 0])) for clause in self.clauses)
        return '\n'.join(lines) + '\n'


def encoding(n, base, targets):
    sat = Formula()
    last = n + len(targets) - 1
    extra = {e: sat.fresh() for e in combinations(range(last+1), 3) if e[-1] >= n}
    for four in combinations(range(last+1), 4):
        faces = list(combinations(four, 3))
        if all(e in extra or e in base for e in faces):
            sat.clauses.append([-extra[e] for e in faces if e in extra])
    totals = [len(base), *targets]
    for step, target in enumerate(targets):
        new, old_size = n + step, totals[step]
        degree = target - old_size
        sat.exact([x for e,x in extra.items() if e[-1] == new], degree)
        for vertex in range(new):
            start = sum(vertex in e for e in base)
            incident = [x for e,x in extra.items() if e[-1] <= new and vertex in e]
            if vertex >= n:
                # Its degree at its own insertion is fixed by the two totals.
                idx = vertex - n
                start = totals[idx+1] - totals[idx]
                incident = [x for e,x in extra.items() if vertex in e and vertex < e[-1] <= new]
            sat.at_least(incident, degree - start)
    return sat, extra


def check(solver, n, base, targets):
    sat, extra = encoding(n, base, targets)
    result = subprocess.run([solver, '-q', '--check', '--lrat', '--checkproof=2'],
                            input=sat.dimacs(), text=True, capture_output=True)
    if result.returncode == 20 and 's UNSATISFIABLE' in result.stdout:
        return None
    if result.returncode != 10 or 's SATISFIABLE' not in result.stdout:
        raise RuntimeError((result.returncode, result.stdout[-500:], result.stderr[-500:]))
    model = {int(x) for line in result.stdout.splitlines() if line.startswith('v ')
             for x in line.split()[1:] if int(x) > 0}
    witness = base | {e for e,x in extra.items() if x in model}
    for step, target in enumerate(targets):
        new, old = n + step, (len(base) if step == 0 else targets[step-1])
        partial = {e for e in witness if e[-1] <= new}
        if len(partial) != target or min(sum(i in e for e in partial) for i in range(new+1)) != target-old:
            raise ValueError('invalid cardinality or minimum degree')
        if any(all(t in partial for t in combinations(four,3)) for four in combinations(range(new+1),4)):
            raise ValueError('returned a tetrahedron')
    return sorted(witness)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('solver')
    parser.add_argument('catalogue', type=Path)
    parser.add_argument('index', help='zero-based index or start:stop range')
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('vertices', type=int)
    parser.add_argument('targets', type=int, nargs='+')
    args = parser.parse_args()
    with (gzip.open(args.catalogue,'rt') if args.catalogue.suffix == '.gz' else args.catalogue.open()) as stream:
        rows = json.load(stream)
    limits = [int(x) for x in args.index.split(':')]
    if len(limits) == 1:
        limits.append(limits[0] + 1)
    if len(limits) != 2 or not 0 <= limits[0] < limits[1] <= len(rows):
        parser.error('index range outside the catalogue')

    def solve(index):
        row = frozenset(map(tuple,rows[index]))
        witness = check(args.solver, args.vertices, row, args.targets)
        return index, 'UNSAT' if witness is None else json.dumps(witness)

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for index, result in pool.map(solve, range(*limits)):
            print(index, result, flush=True)

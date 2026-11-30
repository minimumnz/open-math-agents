"""Reconcile four exhaustive searches and write all established minima."""
import sys
from pathlib import Path

def load(path):
    terms = {}
    for row in Path(path).read_text().splitlines():
        if not row.strip():
            continue
        index, value, *_ = map(int, row.split())
        if index in terms:
            raise ValueError(f"duplicate index {index} in {path}")
        terms[index] = value
    return terms

pairs, mixed, high, roots, square_shapes = map(load, sys.argv[1:])
assert {i: n for i, n in pairs.items() if i >= 31} == mixed
assert roots == square_shapes
assert all(i % 2 and n <= 10**16 for i, n in roots.items())
assert {i: n for i, n in high.items() if n <= 10**12} == {
    i: n for i, n in mixed.items() if i >= 128
}
terms = {}
for records in (pairs, mixed, high, roots):
    for index, value in records.items():
        if terms.setdefault(index, value) != value:
            raise ValueError(f"disagreement at index {index}")
for index, value in sorted(terms.items()):
    print(index, value, sep="\t")

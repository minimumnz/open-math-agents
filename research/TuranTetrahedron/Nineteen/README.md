# A conditional nineteen-vertex bound

If every tetrahedron-free seventeen-vertex triple system has at most 405 triples, the nineteen-vertex maximum lies between 573 and 576 inclusive. The [Lean proof](../NineteenBound.lean) checks the implication and the 573-triple witness. The premise is being tested in the [seventeen-vertex enumeration](../SeventeenDense/).

The premise gives an eighteen-vertex upper bound of 486 by deletion averaging. Suppose a nineteen-vertex family had 577 triples, the largest value permitted by averaging again. Let D(x) be 486 minus the number of triples after deleting x. These nonnegative deficits sum to two. Let E(x,y) be 405 minus the number of triples after deleting distinct x and y. Summing across y gives 15D(x), since each surviving triple of the eighteen-vertex family survives fifteen further deletions.

When D(y) is zero, symmetry and the row sum at y force E(x,y) to vanish for every x. For all x,y, inclusion-exclusion on the two deletions gives E(x,y) ≤ 10+D(x)+D(y) ≤ 14. Consequently E(x,y) ≤ 14D(y). Any x with positive deficit then satisfies 15D(x) ≤ 14(2−D(x)), which is impossible. Yet the deficits sum to two. This excludes 577. The cyclic construction attains 573.

## One-vertex extensions of balanced Kostochka families

The [link checker](./kostochka_links.py) builds the balanced three-column families of [Frohmader, Constructions 2.1 and 2.7](https://arxiv.org/abs/0806.4208), with monochrome rows, a red top row, and irrelevant bottom colour. A k-row family has 3k vertices. The intermediate row colours give the 2^(k−2) masks. The program checks each parent for the claimed size and for tetrahedra. It also checks the explicit extension obtained by adding a red top vertex in column zero. This contributes (5k²−k)/2 triples.

Any extension by one vertex is described by a graph on the parent. Each parent triple forbids its three pairs from all being graph edges. The SAT test asks whether the link can have one more edge than the explicit extension. A larger link also satisfies the same cardinality constraint. To reduce equivalent searches, the program checks permutations against the entire parent before using them, and compares the link to its image in lexicographic order. A largest representative of every automorphism orbit satisfies these comparisons. Any SAT witness is checked directly.

Run from this directory with the CaDiCaL executable used for the [joint SAT checks](../SeventeenDense/README.md#independent-joint-sat-checks).

```sh
python3 kostochka_links.py 4 /path/to/cadical
python3 kostochka_links.py 5 /path/to/cadical
python3 kostochka_links.py 6 /path/to/cadical
```

All four masks for k=4 and all eight for k=5 returned UNSAT. Thus every one of these fifteen-vertex families has sharp one-vertex extension size 60, giving 335 total triples. The larger inputs can also be checked individually with `--masks`.

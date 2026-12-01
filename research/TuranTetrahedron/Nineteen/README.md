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

## Eighteen-vertex families with dense fifteen-vertex cores

Suppose the seventeen-vertex maximum is 405. Every 486-edge family on eighteen vertices is 81-regular, since its eighteen single-vertex deletions average 405 and each has at most 405 triples. Consider such a family with a fifteen-vertex core containing at least 274 triples. Some pair of the three vertices outside the core can be deleted to leave 335 triples, assuming the established sixteen-vertex bound of 335. This follows because the three double-deletion sizes sum to at least 3·405 + 274 − 486 = 1,003. Three deletions of size at most 334 would sum to at most 1,002. The [Lean proof](../DenseEighteen.lean) derives the inequality by comparing the pair codegree of two vertices before and after deleting the third.

The [enumerator](./dense_regular.py) takes the 335-edge sixteen-vertex catalogue from [SeventeenDense](../SeventeenDense/) and groups its inputs by the largest fifteen-vertex deletion. There are 106 types attaining 275 and 504 further types attaining 274. It extends them to 405 triples and verifies a permutation before merging isomorphic intermediates. At the final step a new vertex's link must have degree 81−d at every old vertex of degree d. SAT enforces these exact degrees and excludes the triangles of the old family. Each returned link is checked directly and blocked before the next solution. All models have the same number of edges, so blocking a full present link excludes only that link. The code tests each resulting family against the sixteen balanced Kostochka masks and reports any unclassified family.

```sh
python3 dense_regular.py ../SeventeenDense/output/16-335-dense.json ../Sixteen337/links /path/to/cadical 17-405-dense275.json.gz
python3 dense_regular.py ../SeventeenDense/output/16-335-dense.json ../Sixteen337/links /path/to/cadical 17-405-dense274.json.gz --core-size 274
```

The intermediate catalogue path caches the first stage for this input. Use a fresh path when testing a different input. Together the two searches cover all regular families having a fifteen-vertex core of size at least 274. If the omitted three vertices form an edge, the inclusion-exclusion inequality above is strict, so even 273 core triples suffice to force a 335-triple double deletion. If all double deletions have at most 334 triples, every vertex has at least nine partners attaining 334: the seventeen intervening deletions have only 17·334 − 14·405 = 8 units of deficit. A 334-triple double deletion is equivalent to the deleted pair having codegree ten. There are consequently at least 81 such unordered pairs. In this case a 273-triple core omits a nonedge and all three pairs among its omitted vertices have codegree ten. [Lean proofs](../DenseEighteen.lean)


## Partition bounds for extension searches

Suppose the parent vertices split into k triples, and deleting any one block leaves a smaller parent whose link graph has at most U edges. Write E for the edge count of a candidate link and I for its edges internal to one block. Summing the k smaller bounds gives (k−2)E + I ≤ kU. Each crossing edge survives k−2 deletions and an internal edge survives one more. [Lean counting proof](../PartitionLinks.lean)

For a link with at least 88 edges on eighteen vertices, a partition into six blocks whose complements have link bound 60 therefore contains at most eight internal link edges. The optional `--partition-cuts` mode first checks every smaller Kostochka mask. For each proposed block, it verifies an isomorphism between the induced complement and one of those smaller parents; each retained partition consists of disjoint certified blocks covering every vertex. The selected partitions provide redundant constraints for the original SAT problem. [Partition generation](./partition_cuts.py)

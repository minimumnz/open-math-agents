# The nineteen-vertex maximum is between 573 and 576

The completed [seventeen-vertex enumeration](../SeventeenDense/) excludes 406 triples. Applied to that result, the [Lean proof](../NineteenBound.lean) gives the nineteen-vertex upper bound of 576 and checks the 573-triple witness.

The seventeen-vertex result gives an eighteen-vertex upper bound of 486 by deletion averaging. Suppose a nineteen-vertex family had 577 triples, the largest value permitted by averaging again. Let D(x) be 486 minus the number of triples after deleting x. These nonnegative deficits sum to two. Let E(x,y) be 405 minus the number of triples after deleting distinct x and y. Summing across y gives 15D(x), since each surviving triple of the eighteen-vertex family survives fifteen further deletions.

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

## Completed classification above a 275-triple core

Exactly sixteen isomorphism types of 81-regular, tetrahedron-free families on eighteen vertices contain a fifteen-vertex subsystem with 275 triples. They are precisely the sixteen balanced Kostochka masks. For this regular-family statement the bound on sixteen vertices suffices: regularity gives the 405-triple single deletions directly. The seventeen-vertex upper bound is needed to infer regularity from the edge count alone.

The 106 inputs produced 4,368 labelled first-stage extensions and 494 seventeen-vertex isomorphism types. Exactly 48 of the 494 representatives admitted a regular extension, with one labelled link apiece. Each matched one of the sixteen masks under an explicitly checked permutation, and all sixteen occurred. The counts in mask order 0 through 15 were 1, 2, 3, 2, 3, 4, 3, 2, 3, 4, 5, 4, 3, 4, 3, 2.

An independent [neighbourhood enumerator](./regular_links.cpp) assigns a whole vertex neighbourhood at a time. Its members must lose one unit of residual degree. Two members cannot subsequently be joined if their triple with that vertex belongs to the parent. A still-available neighbouring vertex requiring every remaining incident edge forces its inclusion. Among admissible neighbourhoods of the required cardinality the recursion tries all choices. For each of the [494 intermediate representatives](./17-405-dense275.json.gz) its labelled output matched the SAT solver exactly.

```sh
c++ -O3 -std=c++20 regular_links.cpp -o regular_links
python3 cross_regular.py 17-405-dense275.json.gz ./regular_links /path/to/cadical
```

The expected comparison is `494 48 48 identical labelled links`.

## A nineteen-vertex obstruction

None of those sixteen regular families admits a link of 90 edges. Thus an eighteen-vertex deletion of size 486 containing a 275-triple core cannot occur in a 576-triple nineteen-vertex family if the seventeen-vertex maximum is 405. A family of size 576 must have at least one such 486-triple deletion by averaging, so every such deletion must avoid the 275-triple fifteen-vertex cores. [Lean proof that a 486-triple deletion is necessary](../NineteenBound.lean)

For an independent finite check, restrict a hypothetical link to exactly 90 edges. In every partition into six triples whose complements have link upper bound 60, the partition inequality gives at most 6·60 − 4·90 = 0 within-block edges. Count all perfect partitions by recursively choosing the block containing the first uncovered vertex. A triple belongs to a perfect partition exactly when its complement can be partitioned. The [partition counter](./partition_weights.py) identifies all pairs forced absent this way. The [packing verifier](./pack_regular.py) checks all 918 occurrences of eligible 275-triple complements against the eight smaller masks whose link bound 60 was checked above.

Among the remaining pairs, each parent triple still requires at least one absent pair. In fifteen of the sixteen masks, an explicit collection of pair-disjoint parent triples forces the link below 90 immediately. For mask 10 there are 129 remaining pairs and 39 pair-disjoint triples, so reaching 90 would require exactly one omission per triple and no others. The verifier propagates requirements from the other parent triples and reaches a contradiction after fourteen restrictions. The packing search only proposes a list; the verifier checks membership and pair-disjointness directly.

```sh
python3 pack_regular.py
```

Each of the sixteen output lines ends with `excludes 90`.

The partition identity, the zero-internal-edge consequence at 90, and the bound obtained from pair-disjoint forbidden triples are included in the [Lean verification](../PartitionLinks.lean). The explicit finite packings and the final propagation for mask 10 are checked by the linked Python verifier.

## Regular families with sparse deletions

For an 81-regular eighteen-vertex family let c(x,y) be a pair codegree. Deleting three vertices x,y,z leaves 243 + c(x,y) + c(x,z) + c(y,z) − 𝟙[xyz is a triple] triples. Thus when all fifteen-vertex cores have at most 273 triples, two codegree-eleven pairs through x have their other endpoints joined by a pair of codegree at most nine. Equality forces xyz to belong to the family. [Lean inclusion-exclusion proof](../TripleCodegree.lean)

Consider the subcase in which all codegrees are at most ten and an induced fifteen-vertex core has 273 triples. Its three omitted vertices form a nonedge and each pair among them has codegree ten. For an old vertex i, let b(i) count how many of the three restored pairs make a triple with i. For an old pair ij let l(ij) count its extensions to the three restored vertices. The sum of b is 30; the sum of l is 183. At i, the sum of its incident l values is 81−d(i)−b(i), where d(i) is its degree in the core. Its three codegrees with the restored vertices sum to 81−d(i)+b(i) and each is at most ten. Also l(ij) ≤ 10−c(i,j), using the core codegree on the right.

If b(i)+b(j) is at least four, some restored pair makes a triple with both i and j. The link of ij cannot use both of those restored vertices, so l(ij) ≤ 2. If b(i)=b(j)=3, then l(ij) ≤ 1. Finally, on every core triple the three pair variables sum to at most six, since each restored link must avoid containing the whole triangle.

The [integer bounds check](./sparse_relax.cpp) propagates these necessary inequalities. It excludes 7,474 of the 23,712 possible cores from this particular type of regular completion; 16,238 pass the filter. As a positive check, at codegree cap eleven it retains all 1,524 labelled deletions yielding a 273-triple core across the sixteen known eighteen-vertex families, using the actual status of the restored triple in each case.

```sh
c++ -O3 -std=c++20 sparse_relax.cpp -o sparse_relax
python3 -c 'import gzip,json,sys; rows=json.load(gzip.open("../SeventeenDense/15-273.json.gz","rt")); sys.stdout.writelines("%d %d %d\n"%tuple(t) for row in rows for t in row)' | ./sparse_relax
```

For an individual core the [joint SAT check](./sparse_joint.py) enforces all tetrahedron constraints, final regular degrees, and the pair codegree bounds. The three restored links each have exactly 61 old pairs, since each restored vertex also lies in ten triples with each of the two others. Permuting the restored vertices lets their three old-pair links be ordered lexicographically. The command below checks zero-based catalogue entries in a half-open range.

```sh
python3 sparse_joint.py /path/to/cadical ../SeventeenDense/15-273.json.gz 0 10
```

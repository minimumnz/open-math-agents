# Ties in the one-vertex bound

The sharp one-vertex bound allows multiple maximizers. On the same fixed balanced cyclic core of order 3k there are at least **⌊3k/2⌋ pairwise nonisomorphic tetrahedron-free extensions** attaining it, for every k≥1. Their ordinary hypergraph degree multisets distinguish them even after the added vertex and the colors are forgotten. This statement concerns extensions of a specified core.

## Construction on an intact core

Label the classes A,B,C in the direction of the group arrows from the [equal-class proof](./README.md). Thus in the old triple rule, a doubled class has its singleton in the preceding class in this order. Select a group of size a in A and a group of size b in B. In A and B include all internal link pairs except those entirely within the selected group. Include no C-internal pairs. Add all B–C pairs, all pairs between C and the selected A group, and all pairs between the remaining A vertices and the selected B group. These are pattern I links, so they have no forbidden triangle. Directly, a rainbow triangle would require an A vertex both inside and outside the selected A group; for each bichromatic forbidden triangle the singleton's neighbors in the doubled class form an independent set.

If E denotes the link size, counting the two internal parts and three cross parts gives

    2(B(k)−E) = (k−a−b)(k−a−b+1).

Thus a+b=k and a+b=k+1 both give the sharp link size B(k). The link degrees are

| Vertex type | Number | Degree |
|---|---:|---:|
| Selected A | a | 2k−a |
| Remaining A | k−a | k−1+b |
| Selected B | b | 3k−a−b |
| Remaining B | k−b | 2k−1 |
| C | k | k+a |

For a+b=k take a=1,…,k−1. Exactly b vertices have degree 2k, giving k−1 distinct multisets. The usual cyclic link has exactly k vertices of degree 2k and yields one more multiset.

For a+b=k+1 take a=1,…,⌊k/2⌋. The three entire classes now have degrees 2k−a, 2k−1, and k+a respectively. None reaches 2k, and the minimum degree is k+a, distinguishing all these choices. This gives a total of k+⌊k/2⌋. The old core is regular, so passing to the full hypergraph adds the same constant to each old link degree and appends the same new-vertex degree B(k) to every multiset. Equality of full multisets would imply equality of the link multisets by cancellation. The [construction and direct checker](./same_size.py) verifies these examples at any specified k.

## Missing old triples when all additions contain one vertex

Fix a balanced cyclic family C, a vertex x, and a tetrahedron-free H obtained by additions through x and arbitrary deletions. Let M be the missing cyclic triples avoiding x. Let L be the link at x and d the cyclic degree of x. The [all-orders bound](./AllOrders.md) gives |L| ≤ d+|M|. Suppose |H|=|C|, equivalently |L|=d+|M|.

Every triple of M must then be a triangle in L. Otherwise it needs no repair, and removing one pair from every other active triangle would give an admissible link larger than d. Moreover no two triples of M can share a pair: deleting that pair would repair both at once, also giving an admissible link larger than d after the remaining repairs. Thus the missing old triples meet pairwise in at most one vertex. Removing any one pair from each of their triangles gives an admissible link of exactly d edges. The chosen pairs are distinct and all forbidden triangles in L are among these triangles.

There is a quantitative version even when H has new edges avoiding x. For a pair p of old vertices, let m(p) be the number of missing cyclic old triples containing p. Removing p costs at most one link edge and repairs all m(p) triangles, whether or not p was originally present. Repair the remaining missing old triples separately. This gives

    number of new triples through x + m(p) ≤ number of all missing cyclic triples + 1.

The [Lean proof](./DeletedTriples.lean) verifies the repair argument and this inequality for general finite obstruction families under the complete-core link bound. The graph symmetrization establishing that input bound is a written proof.

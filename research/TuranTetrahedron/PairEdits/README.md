# A pair must carry many of the additions in a counterexample

Fix a balanced cyclic triple system C on three classes of size k>0. Compare it with any tetrahedron-free triple system H on the same vertices. Write A=H∖C for the added triples and D=C∖H for the deleted triples. For a pair p, let dₐ(p) count members of A containing p.

If |H|>|C|, **some deleted triple q has the sum of the three added pair-degrees strictly greater than k**. In particular some pair of q belongs to more than k/3 added triples. This holds relative to every balanced cyclic coloring. A perturbation whose added triples all have pair-degree at most ⌊k/3⌋ cannot improve the construction, regardless of how many vertices the edits involve.

The quantitative bound is

    k |A| ≤ Σ_{q∈D} Σ_{p⊂q, |p|=2} dₐ(p).

To prove it, take any added triple t. If t is monochromatic, each vertex in its successor class completes its three pairs to cyclic triples. If t has two vertices in a class and one in its predecessor, the missing third color does the same. These are exactly the two forbidden color patterns. For each of the k completing vertices, at least one of the other three faces of the four-set must have been deleted. Each such face contains the completing vertex and two members of t. Different completing vertices give distinct deleted faces, so t meets at least k deleted triples in a pair. Now count these overlap incidences from the deleted side. A deleted triple q meets at most the sum of dₐ(p) over its three pairs. This proves the bound. If |H|>|C|, then |A|>|D| and averaging gives the stated strict inequality on one deleted triple.

The [Lean file](../PairConcentration.lean) verifies the weighted inequality and the counterexample criterion, including the link to the balanced construction. The [underlying witness lemma](../BalancedConstruction.lean) retains the individual pair-overlap condition when associating deletions to an added triple.

## Further consequences of the witness argument

For a fixed pair p all added triples containing p have the same completing class W. For a monochromatic pair, take its successor class. For a pair from different classes, take the third class. Put d=dₐ(p), and let m count vertices z∈W for which the cyclic triple p∪{z} is missing. Then

    |D| ≥ m + d(k−m).

For each retained p∪{z} and each added p∪{w}, some face containing w,z and one endpoint of p must be deleted. These d(k−m) requirements concern distinct faces: the vertex in W recovers z, and the other vertex outside p recovers w. None of these deletions contains both endpoints of p. Thus a pair carrying many additions also has to lose many completions, or else there must be many deletions elsewhere.

One can also improve the symmetric-difference bound for strict counterexamples on 3k vertices to at least 4k−3. The [one-vertex theorem](../CyclicLink/AllOrders.md) shows that all added triples cannot have a common vertex. Two of them must intersect in at most one vertex. Indeed, if every two intersect in a pair, choose two distinct triples abc and abd. Any member missing a must be bcd, and any member missing b must be acd. Since neither a nor b is common to every member, all four triples would be present, a tetrahedron.

Each of the two chosen triples forces k deletions. If they are disjoint, no deletion can contain a pair of both. If their common vertex is v, write their other vertices as a,b and c,d. A shared witness must be of the form {v,i,j} with i∈{a,b} and j∈{c,d}. Moreover i must have the completing color of the second triple and j the completing color of the first. There are at most two such faces. Both factors in this product are at most two; for the product to exceed two, a,b must both have the second completing color and c,d must both have the first. With both triples forbidden, this possibility is excluded by the [finite color check](../OverlapColors.lean). Thus |D|≥2k−2 and |A|+|D|≥4k−3. This last argument combines the written one-vertex theorem with the witness lemma and the finite color check.

For example, a strictly better system on 3k vertices cannot have a linear family of additions (no pair repeated) once k≥3. This conclusion concerns the added triples relative to a given balanced coloring; it applies separately to every such coloring.

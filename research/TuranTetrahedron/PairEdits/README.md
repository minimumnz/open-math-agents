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

For a strict counterexample on 3k vertices, at least 2k−2 cyclic triples are deleted and at least 4k−3 triples change. Both conclusions are now kernel-checked. The one-vertex theorem implies that no vertex meets every addition. A family of triples in which every pair shares two vertices either has a common vertex or contains all four faces of a tetrahedron. Thus there are two additions meeting in at most one vertex. [Separated triples](../SeparatedTriples.lean) · [Edit-distance theorem](../EditDistance.lean)

More generally take m selected additions, no two sharing more than one vertex, and let h be the number of unordered pairs of them that meet. At least mk−2h distinct cyclic triples must have been deleted. Each added triple t has k distinct witnesses, indexed by vertices x outside t. Its witness indexed by x lies in t∪{x}. If this witness also contains two vertices of another selected triple s, one of those vertices must be x and the other must lie in t∩s. Thus disjoint additions cannot share witnesses. When t and s meet in one vertex, x has at most two possibilities in s∖t. Summing the overlap costs as the selected triples are added proves the bound. It applies to arbitrary tetrahedron-free systems, including ones below the conjectured maximum. [Packing inequality](../WitnessPacking.lean)

For example, a strictly better system on 3k vertices cannot have a linear family of additions (no pair repeated) once k≥3. This conclusion concerns the added triples relative to a given balanced coloring; it applies separately to every such coloring.

To check the Lean files, include the theorem directory and its `CyclicLink` subdirectory on the Lean module search path. Build `SeparatedTriples` and `WitnessPacking` before `EditDistance`.

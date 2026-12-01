# The sixteen-vertex maximum is 335 or 336

An exhaustive enumeration excludes 337 triples in a tetrahedron-free system on sixteen vertices. Deleting edges preserves tetrahedron-freeness, so this excludes all larger sizes as well. The cyclic construction attains 335.

## Why these families suffice

Write t for the number of triples on v vertices. Every triple survives exactly v−3 of the v vertex deletions. Choose a deletion retaining as many triples as possible. It yields a parent with at least ceil(t(v−3)/v) triples. Equivalently the added vertex has minimum degree in the child.

For t=337 and v=16 this forces a parent with at least 274 triples. The fifteen-vertex maximum is 275. At either size, some deletion on fourteen vertices must retain at least 220 triples, the fourteen-vertex maximum. A 220-edge family on fourteen vertices in turn has a thirteen-vertex deletion of size 173 or 174. The [earlier enumeration](../FiniteEnumeration/) supplies the complete 174-edge catalogue and all twelve-vertex parent catalogues needed to construct the 173-edge catalogue.

For a parent with n vertices and m triples, the added vertex must have degree r=t−m. Its link consists of r of the old pairs. Every old triple must have at least one missing pair, precisely the condition that the extension creates no tetrahedron. If d is the old degree of vertex i and q of its n−1 pairs are missing from the link, its new degree is d+n−1−q. Since the added vertex has minimum degree, q ≤ d+n−1−r. The search enforces this capacity for each old vertex. Once a capacity is saturated, all its remaining pairs must be present. Each further missing pair consumes capacity at two vertices, which bounds the number of omissions still possible. Every child admits at least one choice of parent satisfying these constraints. The reference solver enumerates links without the capacity constraints and the Python driver then tests the minimum-degree condition explicitly.

The enumeration found 286 types with 220 triples on fourteen vertices. They produced 280 types of size 274 and eight types of size 275 on fifteen vertices. None of these 288 parents had an admissible link to 337 edges. This is an external computational proof.

## Reproduction

Generate the input catalogues with the command in [FiniteEnumeration](../FiniteEnumeration/) and then run the following commands from this directory.

```sh
g++ -std=c++20 -O3 links.cpp -o links
python3 enumerate_bound.py ./links ../FiniteEnumeration/catalogues output > result.txt
diff expected.txt result.txt
```

The columns give the vertex count, target number of triples, number of parents tested, number of qualifying labelled links, and number of child isomorphism types. To check with the independent binary-branching link search, run

```sh
g++ -std=c++20 -O3 ../SixteenBound/verify_links.cpp -o reference
python3 enumerate_bound.py --reference ./reference ../FiniteEnumeration/catalogues reference-output > reference.txt
diff expected.txt reference.txt
```

The remaining size 336 has a special feature. If all its fifteen-vertex deletions have at most 273 triples, each must have exactly 273, because 336 × 13 = 16 × 273. Such a family is regular of degree 63. The [Lean source](../SixteenDeficits.lean) verifies this implication and two counting steps from the earlier 338-edge argument.

The search also excluded a 336-edge extension from all 288 parents when the added vertex has minimum degree. Thus any 336-edge family must be regular of degree 63. Run the driver with `--dense-336` to include this check. Its additional output line is `16 336 288 0 0`. The regular case remains unresolved by this computation.

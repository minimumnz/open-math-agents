# Testing the regular sixteen-vertex case

The [preceding enumeration](../Sixteen337/) rules out 337 triples. It also shows that any tetrahedron-free family on sixteen vertices with 336 triples has degree 63 at every vertex. The cyclic construction gives 335 triples. This directory tests the remaining regular case.

## Reduction to two deleted vertices

For a pair x,y, let c(x,y) count the triples containing both. Deleting x and y from a 336-edge regular family leaves 336 − 63 − 63 + c(x,y) = 210 + c(x,y) edges. The fourteen-vertex upper bound of 220 gives c(x,y) ≤ 10. Each vertex has fifteen partners and its pair counts sum to 2 × 63 = 126, so at least one pair has count at least 9. The [Lean proof](../SixteenPairs.lean) also obtains this lower bound by deletion averaging.

Choose a pair x,y whose count k is as large as possible. Thus k is 9 or 10, and the family H after deleting both has 219 or 220 edges respectively. Restoring x alone gives 273 edges. Among all vertex deletions of this intermediate family, deleting x maximizes the remaining edge count: deleting a different vertex z leaves 210 + c(z,y) ≤ 210 + k. Equivalently x has minimum degree in the intermediate family. Restoring y gives the full regular system.

## Enumerating links

A link consists of pairs of old vertices. Selected pairs become triples when the new vertex is added. Each old triple must have at least one unselected pair to avoid a tetrahedron. Pair counts in every induced subfamily are at most k. Hence an old pair already having count k must be unselected, and each old vertex can have at most k selected incident pairs.

At the first restoration the added vertex has minimum degree. If its degree is r and an old vertex has degree d on n old vertices, the number of its unselected incident pairs is at most d+n−1−r. At the second restoration all final degrees must equal r=63, so the same formula is an equality. Both solvers apply these constraints. The first partitions solutions at an unmet triple. The second branches on one pair at a time. The Python driver tries every first link returned and supplies each resulting labelled system to the second restoration.

## Reproduction

Run the [earlier catalogue build](../FiniteEnumeration/) and the [337-edge calculation with the dense 336-edge check](../Sixteen337/). In the commands below, the respective catalogue directories are `../FiniteEnumeration/catalogues` and `../Sixteen337/output`. From this directory run

```sh
python3 fourteen.py ../Sixteen337/links ../Sixteen337/output/13-173.json ../FiniteEnumeration/catalogues/13-174.json 14-219.json
g++ -std=c++20 -O3 pair_links.cpp -o pair_links
python3 regular.py ./pair_links 14-219.json 9
python3 regular.py ./pair_links ../Sixteen337/output/14-220.json 10
```

The extra fourteen-vertex catalogue uses exactly the same maximum-deletion argument as before. A parent needs at least ceil(219 × 11 / 14) = 173 triples on thirteen vertices. The input catalogues cover both possible parent sizes. The driver checks isomorphisms by full vertex permutations. It found 219,034 qualifying labelled extensions from 13,715 parents, giving 34,458 types.

To repeat the regular case with the independent binary-branching solver, compile `reference_pair.cpp` and use that executable in the same two invocations of `regular.py`. To use the unrestricted reference solver for the earlier catalogue build, pass `--reference` to `fourteen.py` and supply the executable built from `../SixteenBound/verify_links.cpp`.

For k=9 the binary-branching reference solver tested all 34,458 parents of size 219. It found 44,136 possible first links and zero second links. A hypothetical 336-triple family must therefore have a pair of count 10, and deleting that pair must leave one of the 286 extremal fourteen-vertex families. The k=10 computation uses the separate 220-edge catalogue.

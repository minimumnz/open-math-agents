# The exact maximum on sixteen vertices is 335

The largest tetrahedron-free family of triples on sixteen vertices has **335** triples. The lower bound is an explicit cyclic construction checked in [Lean](../SixteenConsequences.lean). The upper bound uses external exhaustive enumeration.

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

For k=10 all 286 parents yielded 87,864 possible first links and zero second links. This finishes the regular case and the upper bound. The two first-link counts are labelled counts with a fixed parent representative. Different links can give isomorphic children.

## Combined search for k=10

The completed k=10 run used a C++ driver that passes each first link directly to the second search. It also uses the known maximum of 174 edges on thirteen vertices. For any three old vertices a,b,c, deleting them from a 336-edge regular system leaves 336 − 3 × 63 + c(a,b) + c(a,c) + c(b,c) − 𝟙[abc is an edge]. Consequently their three final pair counts sum to at most 27 + 𝟙[abc is an edge]. Each pair selected in the second link increases one of those counts by one. The solver enforces this inequality on every old triple. The stand-alone reference solver can check the same case without it. An independent first-stage count also gave 87,864.

```sh
g++ -std=c++20 -O3 paired_search.cpp -o paired_search
python3 combined.py ./paired_search ../Sixteen337/output/14-220.json 10
```

The expected last line is `10 286 87864 0`. By deletion averaging the sixteen-vertex upper bound implies at most 406 edges on seventeen vertices and at most 487 on eighteen. The cyclic examples have 405 and 486 respectively. The Lean file verifies the examples and these implications conditional on the sixteen-vertex upper bound. The all-orders Turán problem remains open.

An independent binary-branching solver subsequently finished all 286 last-case parents. It found the same 87,864 first links and zero second links without using the three-deletion pruning inequality. To reproduce that final comparison, compile [paired_reference.cpp](./paired_reference.cpp) with the command above in place of `paired_search.cpp`, then pass the resulting executable to `combined.py`. This cross-check covers the k=10 extension computation; the parent catalogue is an input to both solvers.

The reference search for fourteen-vertex systems with 219 triples also finished. On every one of the 13,715 thirteen-vertex parent representatives, the unrestricted solver, filtered to minimum-degree extensions, produced exactly the same set of labelled children as the minimum-degree solver. The comparison tested 219,034 qualifying extensions before isomorphism reduction.

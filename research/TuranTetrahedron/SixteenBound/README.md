# At most 337 triples on sixteen vertices

Every tetrahedron-free triple system on sixteen vertices has at most 337 edges. The cyclic construction gives 335. This calculation leaves the cases 336 and 337 unresolved. It uses the thirteen-vertex catalogue and the bounds of 174, 220 and 275 on thirteen, fourteen and fifteen vertices from [the preceding enumeration](../FiniteEnumeration/).

## A 338-edge family would have a specific chain of deletions

Suppose a sixteen-vertex family has 338 edges. Call a vertex good if deleting it leaves 275 edges. For each vertex x put δ(x) = 275 − |F−x|. Then δ(x) is a nonnegative integer, the degree of x is 63 + δ(x), and the sum of all δ(x) equals 16 × 275 − 13 × 338 = 6. Hence at least ten vertices are good and between one and six are bad.

Every fifteen-vertex family with 275 edges is regular of degree 55. Indeed each vertex deletion leaves at most 220 edges, so every degree is at least 55, and the average is 55. After deleting any good vertex a, this implies that the number of triples containing a and any other vertex x is 8 + δ(x).

Take two good vertices a,b and a bad vertex z. Inclusion-exclusion shows that the number of edges after deleting all three is 173 + δ(z) − 𝟙[{a,b,z} is an edge]. It is at most 174 by the thirteen-vertex upper bound. If every such triple deletion left at most 173 edges, then every triple consisting of two good vertices and one bad vertex would be present. Fixing a bad vertex shows that no three good vertices could form an edge, since the four vertices would then be a tetrahedron. But every good pair belongs to exactly eight triples and there are at most six bad vertices. This contradiction gives a,b,z whose deletion leaves exactly 174 edges.

Restoring z, then b, then a gives successive edge counts 174, 220, 275, 338. For the first step, deleting a and b from the full family leaves 338 − 63 − 63 + 8 = 220 edges. Thus it suffices to extend the complete catalogue of 174-edge systems on thirteen vertices along these three steps. Edge removal preserves tetrahedron-freeness, so excluding 338 also excludes larger sizes.

## Check the remaining finite cases

Generate the catalogue as described in the preceding enumeration. From this directory run

```sh
g++ -std=c++20 -O3 verify_links.cpp -o verify_links
python3 bound.py ./verify_links ../FiniteEnumeration/catalogues/13-174.json
```

The search tests every link at each prescribed size. It checks isomorphisms using explicit vertex permutations. Skipping a duplicate preserves all possible further extensions, since any isomorphism extends to the newly added vertex. The output gives the input class count, the number of labelled links, and the output class count at each step.

# Dense fifteen-vertex subsystems in a hypothetical seventeen-vertex improvement

The cyclic system on seventeen vertices has 405 triples. The [sixteen-vertex result](../SixteenExact/) bounds the seventeen-vertex maximum by 406. If a tetrahedron-free family with 406 triples exists, at least six of its vertex deletions have 335 triples. Every one of those sixteen-vertex deletions has all fifteen-vertex subsystems of size at most 273, and at least three of size exactly 273.

To get the first count, the sum of the seventeen deletion sizes equals 14 × 406. Their deficits from 335 sum to just 17 × 335 − 14 × 406 = 11. Thus at most eleven deletions can have a positive deficit. If a 335-edge family on sixteen vertices has all deletions of size at most 273, the deficits of its deletions from 273 sum to 16 × 273 − 13 × 335 = 13. At least three attain 273. [Lean proofs of both counts](../DeletionMultiplicity.lean)

For the intervening restriction, enumerate all sixteen-vertex systems of size 335 whose largest fifteen-vertex deletion has size 274 or 275. Begin with the complete catalogues of 280 and eight families at those sizes. Extend them by a vertex of minimum degree, which is exactly the condition that the parent is a largest deletion. There were 4,887 labelled extensions and 610 child isomorphism types. Exhaustively extending all 610 to 406 triples with a minimum-degree new vertex gave zero links. Any 335-edge vertex deletion of a 406-edge system is a largest deletion, so this excludes every such dense parent. The cases whose largest fifteen-vertex deletion has size 273 remain unresolved by this calculation.

Generate the input catalogues following [Sixteen337](../Sixteen337/). From this directory run

```sh
python3 check.py ../Sixteen337/links ../Sixteen337/output output
```

The expected output is

```text
16 335 288 4887 610
17 406 610 0 0
```

The columns give the vertex count, target edge count, input parents, labelled qualifying links, and output isomorphism types. The option `--reference` uses the unrestricted binary-branching solver from [SixteenBound](../SixteenBound/) and checks the minimum-degree condition explicitly.

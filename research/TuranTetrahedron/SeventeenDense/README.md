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

## Fifteen-vertex parents with 273 triples

Every fifteen-vertex family with 273 triples has a largest fourteen-vertex deletion of size 219 or 220 by deletion averaging. Extending all 34,744 parent representatives at those sizes gave 161,849 labelled minimum-degree extensions and 23,712 isomorphism types. Of these, 7,352 have a largest deletion of size 219 and 16,360 have one of size 220. These are the possible fifteen-vertex parents in the unresolved 273-to-335-to-406 calculation.

The [compressed catalogue](./15-273.json.gz) stores each representative as a sorted list of triples labelled from 0 to 14. Run the following independent validity and degree-profile check on it.

```sh
python3 audit_fifteen.py 15-273.json.gz
```

The audit checks each of the 23,712 representatives for distinct triples and tetrahedron-freeness. It also counts how many vertices realize its largest deletion. Among the representatives with maximum 219, only two have eleven such vertices. Among those with maximum 220, 10,345 have a unique maximizing deletion. Completeness uses the parent enumeration and its isomorphism test.

To regenerate this catalogue after building both fourteen-vertex inputs, run

```sh
python3 ../SixteenExact/fourteen.py ../Sixteen337/links ../SixteenExact/14-219.json ../Sixteen337/output/14-220.json 15-273.json --fifteen
```

The direct two-stage extension check accepts either deletion-size stratum. It restores a minimum-degree vertex to reach 335 triples and then a minimum-degree vertex to reach 406, writing out any qualifying 406-edge family. Intermediate counts are labelled chains and can include isomorphic families. For example, run

```sh
python3 sparse_chains.py 15-273.json.gz ../Sixteen337/links 219 --workers 3
```

The direct check for maximum deletion 219 completed with `done 219 7352 69 0`. Across all 7,352 inputs, 69 labelled minimum-degree extensions reached 335 triples on sixteen vertices. None extended to 406 triples on seventeen vertices. Therefore every 273-triple largest deletion in a hypothetical 335-to-406 chain must itself have a fourteen-vertex deletion with 220 triples. The 16,360-input stratum with maximum 220 still requires a separate check.

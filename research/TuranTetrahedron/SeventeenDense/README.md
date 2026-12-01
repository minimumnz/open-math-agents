# The exact maxima on seventeen and eighteen vertices

The maximum number of triples in a tetrahedron-free family is **405 on seventeen vertices** and **486 on eighteen vertices**. The finite exclusion at seventeen uses exhaustive computation. Lean checks the cyclic witnesses, deletion bounds, and the [four possible chains of largest deletions](../SeventeenChains.lean). The upper bound on nineteen vertices is therefore 576, with a known construction attaining 573. [Nineteen-vertex proof](../NineteenBound.lean)

The cyclic system on seventeen vertices has 405 triples. The [sixteen-vertex result](../SixteenExact/) bounds the seventeen-vertex maximum by 406. If a tetrahedron-free family with 406 triples exists, at least six of its vertex deletions have 335 triples. Every one of those sixteen-vertex deletions has all fifteen-vertex subsystems of size at most 273, and at least three of size exactly 273.

To get the first count, the sum of the seventeen deletion sizes equals 14 × 406. Their deficits from 335 sum to just 17 × 335 − 14 × 406 = 11. Thus at most eleven deletions can have a positive deficit. If a 335-edge family on sixteen vertices has all deletions of size at most 273, the deficits of its deletions from 273 sum to 16 × 273 − 13 × 335 = 13. At least three attain 273. [Lean proofs of both counts](../DeletionMultiplicity.lean)

For the intervening restriction, enumerate all sixteen-vertex systems of size 335 whose largest fifteen-vertex deletion has size 274 or 275. Begin with the complete catalogues of 280 and eight families at those sizes. Extend them by a vertex of minimum degree, which is exactly the condition that the parent is a largest deletion. There were 4,887 labelled extensions and 610 child isomorphism types. Exhaustively extending all 610 to 406 triples with a minimum-degree new vertex gave zero links. Any 335-edge vertex deletion of a 406-edge system is a largest deletion, so this excludes every such dense parent. The separate checks below cover all cases whose largest fifteen-vertex deletion has size 273.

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

Every fifteen-vertex family with 273 triples has a largest fourteen-vertex deletion of size 219 or 220 by deletion averaging. Extending all 34,744 parent representatives at those sizes gave 161,849 labelled minimum-degree extensions and 23,712 isomorphism types. Of these, 7,352 have a largest deletion of size 219 and 16,360 have one of size 220. These are the possible fifteen-vertex parents in the 273-to-335-to-406 calculation.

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

The direct check for maximum deletion 219 completed with `done 219 7352 69 0`. Across all 7,352 inputs, 69 labelled minimum-degree extensions reached 335 triples on sixteen vertices. None extended to 406 triples on seventeen vertices. Therefore every 273-triple largest deletion in a hypothetical 335-to-406 chain must itself have a fourteen-vertex deletion with 220 triples. The second check completed with `done 220 16360 2939 0`. It exhausted the remaining 16,360 fifteen-vertex inputs, found 2,939 labelled intermediate systems with 335 triples, and found zero extensions to 406 triples. Together with the 610 dense sixteen-vertex types above, this exhausts every possible largest-deletion chain. The sixteen-vertex bound excludes larger seventeen-vertex systems by averaging. At eighteen vertices averaging now gives at most 18·405/15 = 486. Both bounds coincide with their cyclic witnesses. [Lean verification of the lower bounds and the eighteen-vertex implication](../SixteenConsequences.lean)

The second command is

```sh
python3 sparse_chains.py 15-273.json.gz ../Sixteen337/links 220 --workers 6
```

## Codegree of the two restored vertices

In a 273 → 335 → 406 chain let S be the old vertices adjacent to the restored pair, s = |S|, and W the other old vertices. The two ordinary link graphs on the 15 old vertices have 133−s edges in total. Within S a pair can be present in at most one graph. All other pairs have capacity two. The number of unused slots under these caps is therefore

    D = 210 − choose(s,2) − (133−s).

In particular s cannot equal 15. For s = 14 the budget is zero. If w is the unique outside vertex, every pair from w to S occurs in both graphs. Any parent triple wab forces ab to be absent from both, contradicting zero slack. Every catalogue parent has minimum degree at least 53, so such a triple exists.

For s = 13 the budget is twelve. For each w in W, let T be those vertices of S joined to w in both graphs. Every vertex in S outside T costs at least one unused slot between w and S. Every parent triple wab with a,b in T costs one unused slot inside S, as ab must be absent from both graphs. Such an inside slot can be counted for at most q = |W| different w. Consequently

    sum over w in W of min over T ⊆ S [q (|S|−|T|) + edges(link_w[T])] ≤ qD.

The [subset calculation](./overlap_screen.cpp) evaluates the left side for all 105 possible two-element sets W for each of the 23,712 catalogue parents. All 2,489,760 choices violate the inequality. To reproduce:

```sh
c++ -O3 -std=c++20 overlap_screen.cpp -o overlap_screen
python3 -c 'import gzip,json,sys; rows=json.load(gzip.open("15-273.json.gz","rt")); sys.stdout.writelines("%d %d %d\n"%tuple(t) for row in rows for t in row)' | ./overlap_screen 13 | sort | uniq -c
```

Expected output: `23712 0 105`. The final columns give surviving sets and tested sets per parent. The recurrence starts with the induced edge count on each subset, then processes each vertex once, allowing it to be removed at cost q. For the lower bound on s, deleting either restored vertex leaves at most 335 triples, so inclusion-exclusion gives s ≥ 406 + 273 − 2·335 = 9. The two restored vertices in a candidate chain must therefore have codegree between 9 and 12 inclusive.

## Independent joint SAT checks

[The SAT encoding](./joint_extension.py) takes a fixed labelled parent and assigns a variable to each possible triple using a restored vertex. A four-set whose old faces are all present gives a clause forbidding all its remaining faces from being present. Unary counters enforce the specified size at each stage and require each restored vertex to have minimum degree when added. The solver checks unsatisfiability internally. Any satisfying assignment is decoded and its sizes, minimum degrees, and four-sets are checked directly. The [small-instance test](./test_joint.py) compares against direct recursive enumeration for all 504 tested size sequences from three to six vertices, of which 53 are feasible.

For example, run these checks with a CaDiCaL build supporting LRAT checking:

```sh
python3 test_joint.py /path/to/cadical
python3 joint_extension.py /path/to/cadical 15-273.json.gz 7352 15 335 406
python3 joint_extension.py /path/to/cadical 14-220.json.gz 0 14 273 335 406
```

The fifteen-vertex example has a valid 335-triple intermediate and its joint check returns UNSAT. The fourteen-vertex check returned UNSAT on entry 0 of the fourteen-vertex catalogue used here. It excludes all three-stage minimum-degree chains from that labelled parent in one instance. An index range, such as `0:286`, selects multiple parents.


## Independent neighbourhood search

The [row solver](./terminal_rows.cpp) chooses the complete link neighbourhood of one old vertex at a time. If two chosen neighbours form a parent triple together with that vertex, their mutual pair is forbidden on later rows. Each old vertex has a residual degree requirement because the restored vertex has minimum degree. With R edges still to assign, twice R minus the sum of residual requirements is the slack available across all vertices. The solver exhausts every compatible neighbourhood cardinality and every subset of that cardinality, returning when the target is impossible or all rows have been assigned.

```sh
c++ -O3 -std=c++20 terminal_rows.cpp -o terminal_rows
python3 test_rows.py ./terminal_rows
python3 rows_check.py ./terminal_rows output/16-335-dense.json 16 335 406
python3 rows_check.py ./terminal_rows 15-273.json.gz 15 273 335 406 --max-deletion 219
python3 rows_check.py ./terminal_rows 15-273.json.gz 15 273 335 406 --max-deletion 220
```

The solver agreed with direct subset enumeration on all 406 small target pairs tested, including 53 with solutions. It separately excluded all 610 dense sixteen-vertex parents. Both sparse replays finished. They returned `done 7352 69 0` and `done 16360 2939 0`, matching the first solver on every group total. Combined with the 610 dense-parent check, this independently repeats the entire extension exclusion using the same input catalogues. The catalogue construction is a shared dependency. The twelve Lean modules supporting the deletion arguments and lower witnesses also compiled from a clean directory using the published sources and the pinned project toolchain.

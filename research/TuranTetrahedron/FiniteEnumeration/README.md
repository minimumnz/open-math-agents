# The tetrahedron problem on fourteen and fifteen vertices

We obtain 220 and 275 as the maximum numbers of triples on fourteen and fifteen vertices, respectively, in a family containing no complete set of four vertices. The fourteen-vertex upper bound comes from exhaustive computation. The fifteen-vertex upper bound follows by averaging. The general Turán conjecture remains open. Frohmader describes the cyclic construction and cites Spencer’s verification through thirteen vertices. [Frohmader, *More Constructions for Turán’s (3,4)-Conjecture*](https://pi.math.cornell.edu/~froh/turanconj.pdf)

## Lower bounds

Number vertices from zero and place each in the class given by its residue modulo three. Include each triple meeting all three classes and each triple with two vertices in class i and one in class i+1 modulo three. If a class has three vertices of a four-set, the triple on those vertices is absent. A four-set with class sizes 2,2,0 has at least one triple pointing in the wrong direction. A four-set with class sizes 2,1,1 has a triple on the doubled class and its predecessor. This exhausts the four-set patterns. The driver constructs the families, counts their edges, and checks every four-set.

## Upper bounds

Write m for the number of edges on v vertices. Summing the edge counts after deleting each of the v vertices counts every triple exactly v−3 times. At least one deletion therefore has at least ceil(m(v−3)/v) edges. If a family with more than a proposed maximum exists, removing edges produces one with exactly one more than that maximum.

Start with all labelled four-vertex families of the sizes required by deletion. At each new order, take one representative of every previously retained isomorphism class at each admissible parent size. Add a vertex. Its incident triples correspond to pairs of old vertices, called its link. The extension is tetrahedron-free exactly when every old triple has at least one of its three pairs missing from the link. The required edge count determines the number of missing pairs exactly.

The C++ program enumerates missing-pair sets of the prescribed size. It selects an unmet triple and branches on which of its available pairs is the first one omitted. Earlier pairs in that branch are forced present. These alternatives partition the solutions. A collection of unmet triples with pairwise disjoint available-pair sets needs a different omission for each member. The program prunes a branch if these omissions exceed its remaining budget, or if an unmet triple has no available pair. Once all constraints are met it tries every way to spend the remaining budget.

The Python driver tests isomorphism by extending vertex bijections. Pair codegrees and sorted codegree profiles prune impossible bijections. Every discarded duplicate has a complete permutation that the driver explicitly checks against its entire edge set. Failure to find an isomorphism retains the family. Every newly retained representative also undergoes a direct tetrahedron check.

The program works up from four vertices with no input catalogue. For each intermediate order it tries one edge above the cyclic construction and checks that the resulting list is empty. Its only lower cutoff for a parent order is the deletion inequality. In particular, any 221-edge family on fourteen vertices would have a thirteen-vertex deletion with at least 174 edges. The enumeration rules out 175 edges on thirteen vertices and retains 138 types with 174. None admits the required 47-edge link. On fifteen vertices deletion now gives at most floor(15 × 220 / 12) = 275.

## Reproduction

Use Python 3.10 or later and a C++20 compiler supporting 128-bit integers. From this directory run

```sh
g++ -O3 -std=c++20 link_search.cpp -o link_search
python3 enumerate.py ./link_search --catalogues catalogues > run.txt
diff expected.txt run.txt
```

The four columns give vertex count, target edge count, number of labelled extensions before isomorphism checks, and number of representative families. The first row counts labelled four-vertex families directly. The final line gives the fifteen-vertex deduction.

A second link enumerator uses a ternary assignment for each pair. It splits on a single pair, propagates forced omissions, and fixes every pair outside a saturated collection of disjoint clauses as present. It can replace the first link enumerator in the entire induction.

```sh
g++ -O3 -std=c++20 verify_links.cpp -o verify_links
python3 enumerate.py ./verify_links > verify.txt
diff expected.txt verify.txt
```

An additional check encodes the final link problem as SAT. Each of the 78 variables represents an omitted pair. Each old triple gives a three-variable clause requiring an omission, and a sequential counter permits at most 31 omissions. CaDiCaL can check its own LRAT derivations during solving. With CaDiCaL 2.1.2 run

```sh
python3 terminal_sat.py /absolute/path/to/cadical catalogues/13-174.json
```

This command should print one UNSAT result per representative, numbered from 0 through 137. The SAT check covers the last extension step. The Python and C++ enumeration establishes the parent catalogue. The accompanying Lean file verifies the explicit witnesses, the reduction of the fourteen-vertex upper bound to a thirteen-vertex extremal bound and its link condition, and the deduction for fifteen vertices. The full family enumeration is checked by external programs. [Lean statements and proofs](../FourteenCriterion.lean)

## Recorded run

Both extension programs reproduced every line of the expected table, including the labelled extension counts. A separate enumeration that restricted each parent to a deletion of maximum size also produced 138 terminal parent types. A bijection between its catalogue and the full rerun was checked by explicit vertex permutations. CaDiCaL returned UNSAT with internal LRAT checking for every one of those 138 types.

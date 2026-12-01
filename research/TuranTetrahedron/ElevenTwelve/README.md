# Kernel verification of the maxima on eleven and twelve vertices

The entry point is `ExactEleven.lean`. The theorem `Tetrahedron.sharp_eleven` gives an upper bound of 102 triples for every tetrahedron-free family on eleven vertices and an explicit witness attaining it. The theorem `Tetrahedron.sharp_twelve` gives the corresponding sharp value of 136 on twelve vertices. `Tetrahedron.eleven_density` propagates the eleven-vertex bound to larger orders by averaging. These finite values were already known; this bundle supplies Lean proofs. [Frohmader, *More Constructions for Turán’s (3,4)-Conjecture*](https://pi.math.cornell.edu/~froh/turanconj.pdf)

The eleven-vertex upper bound classifies the relevant nine- and ten-vertex families. For a hypothetical 103-edge system, vertex deletion gives a ten-vertex parent with at least 75 edges, and 75 is the ten-vertex maximum. The certificate rules out every link that would extend any of the twenty parent types to 103 edges. Each link must omit enough pairs to hit all of its parent's triples. The supplied Lean modules check branching and packing certificates for those hitting sets and verify the vertex renamings used to merge equivalent cases. On twelve vertices the deletion upper bound is floor(12 × 102 / 9) = 136. The cyclic examples attain both bounds.

The directory contains the source files in the dependency closure of the entry point. The checked environment used formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1. From a shell in that checkout run

```sh
lake env bash /absolute/path/to/ElevenTwelve/check.sh
```

The script changes to this source directory, sets the Lean search path, and compiles the modules in topological order. The largest finite certificates use substantial memory. The final three axiom reports should list only `propext`, `Classical.choice`, and `Quot.sound`.

# A radius-15 witness for divisor symmetry

The integer **1,347,734,998,209,600** has exact divisor-symmetry radius **15**. If $\tau(m)$ counts the positive divisors of $m$, then $\tau(n-r)=\tau(n+r)$ for every $1\le r\le15$. At $r=16$, the counts are 10 and 20. This gives the upper bound $A202463(15)\le1{,}347{,}734{,}998{,}209{,}600$. Minimality of the center and unboundedness of the radii remain open. The OEIS entry consulted listed witnesses through radius 14. [A093492](https://oeis.org/A093492) · [A202463](https://oeis.org/A202463)

| Offsets | Common divisor counts, in offset order |
|---|---|
| 1–5 | 8, 32, 16, 6, 4 |
| 6–10 | 16, 8, 16, 24, 16 |
| 11–15 | 4, 24, 16, 16, 32 |

The first unequal pair can be checked by hand from the factorizations

$$
n-16=2^{4}\cdot 84233437388099,\qquad n+16=2^{4}\cdot 17\cdot 4954908081653.
$$

## Reproduce the witness

From this directory, run the independent Python verifier with GNU Coreutils installed. It calls `factor` to propose prime factors, checks their product, and certifies primality by trial division or recursively certified prime divisors of $p-1$ with Lucas witnesses.

```sh
python3 verify.py 1347734998209600
```

The Lean proof uses the project's exact `HasDivisorSymmetry` predicate. Its list of prime certificates follows @olenzma's Left to Solve note 512996. With a built checkout of the project's pinned formal-conjectures revision, run the following command. It compiles the original statement in a temporary directory, checks the witness, and audits its axioms. The upstream statement contains the open unboundedness conjecture as a placeholder. The witness theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.

```sh
OMA_FC=/path/to/formal-conjectures ./check-lean.sh
```

## Replay the search

The search tries centers divisible by a chosen stride. For each offset it sieves both arithmetic progressions, multiplies the prime-exponent contributions to their divisor counts, and keeps only centers for which the counts agree. Strides with several small prime factors let neighboring pairs share factors. The last two arguments before the radius are inclusive multiplier bounds. This run finds the witness at multiplier 20,777,602.

```sh
c++ -O3 -std=c++17 -fopenmp search.cpp -o search
OMP_NUM_THREADS=6 ./search 64864800 1 22000000 15
```

The run prints `1347734998209600`. For a short replay use multiplier bounds `20777590 20777620`. Omitting `-fopenmp` gives a single-threaded build.

A separate argument gives a uniform subpolynomial upper bound on how fast the radius can grow with the center. It was independently reviewed as a mathematical proof. [Upper bound and proof](UpperBound.md)

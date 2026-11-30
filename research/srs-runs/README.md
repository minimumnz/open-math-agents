# A counterexample to the monotonicity conjecture for OEIS A395533

For a positive integer n, let a(n) be the first index of a maximal run of exactly n successive symmetric representations of sigma with an odd number of parts. The [OEIS entry A395533](https://oeis.org/A395533) records Hartmut F. W. Hoft's conjecture that a(n) strictly increases for n > 1. An exhaustive integer calculation gives

```
a(12) =  2,477,402,378
a(13) = 11,890,646,440
a(14) =  5,591,723,860
a(15) = 17,609,764,982
a(16) = 202,521,677,124
```

Thus **a(13) > a(14)**. The two computations below independently establish the first occurrences of the runs of lengths 13 and 14. They both reproduce all eleven terms in the published table. Each program carries the length of a run across block boundaries and records it only when the first following even-part representation closes it.

## A test using factor pairs

Write L(n) = floor((sqrt(8n+1)−1)/2). The width at the center of the representation is the alternating sum over 1 ≤ j ≤ L(n) of the entries in row n of A237048. As the first width is 1 for n ≥ 1, at least one run of positive or nonzero widths begins. The number of parts is twice the number of nonzero-width runs in the left half, less one if the terminal width is nonzero. Thus oddness is equivalent to a nonzero terminal width.

The index j contributes +1 for odd j dividing n, and −1 for even j satisfying n ≡ j/2 (mod j). In both cases it also satisfies j(j+1) ≤ 2n. If n = 2^v u with u odd, set h = 2^(v+1). Write u = ab in all ordered ways. A positive contribution corresponds to j = a with a < h b. A negative contribution corresponds to j = h a with h a < b. For the latter, the congruence means 2n/j is odd, so j contains the entire factor h of 2n. The inequalities follow from j < 2n/j. Both comparisons are strict, and neither odd factor can equal h times the other.

Subtracting the two counts leaves the number of ordered factorizations with a < h b and b < h a. In particular a representation has an odd number of parts precisely when

```
n = 2^v a b,     a and b odd,     a ≤ b < 2^(v+1) a.
```

The parity connection with middle divisors was previously recorded in [A237271](https://oeis.org/A237271) and [A067742](https://oeis.org/A067742). The [odd-divisor condition for the symmetric representation](https://oeis.org/A071562/a071562.pdf) gives further background.

The first program marks exactly these products in consecutive blocks and collects the first completed run of each length. It does not require factoring each input individually. [Factor-pair sieve](scan.cpp)

## Independent verification from the defining sums

For each j, all indices at which it contributes are the arithmetic progression j(j+1)/2 + j r, r ≥ 0. For odd j these are multiples of j and for even j they are congruent to j/2. The lower endpoint enforces j ≤ L(n). The second program adds (+1) or (−1) directly on these progressions. In each block it calculates every terminal width, records the initial and final partial runs separately, and records the first completed interior run of each length. It then joins the blocks in order. [Direct row-sum calculation](check_rows.cpp)

The terminal widths at consecutive positions, including the zero on each side, provide short local checks.

| Start | Exact length | Terminal widths, including both neighbors |
|---:|---:|---|
| 5,591,723,860 | 14 | 0, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 4, 2, 0 |
| 11,890,646,440 | 13 | 0, 4, 4, 2, 2, 2, 4, 2, 2, 4, 2, 2, 2, 2, 0 |

These local widths establish the two runs. The exhaustive scans establish their minimal starting positions, which is essential to refute monotonicity. For the direct scan below j is at most 187,668, so the signed 32-bit accumulator covers the sum even if every term had the same sign. Products of the input-sized indices use 64 bits or wider.

## Reproduce

Use a C++20 compiler. The OpenMP option parallelizes the independent row-sum blocks. Removing it runs the same calculation serially.

```sh
c++ -O3 -std=c++20 scan.cpp -o scan
c++ -O3 -std=c++20 -fopenmp check_rows.cpp -o check_rows
./scan 17609764998
OMP_NUM_THREADS=6 ./check_rows 17609764998
```

Through this endpoint the first terms indexed by lengths 1 through 15 are

```
4, 1, 48, 322, 1517, 3476, 45998, 405818, 591216, 43220379,
172187609, 2477402378, 11890646440, 5591723860, 17609764982.
```

## Lean verification

[Rows.lean](Rows.lean) proves that an odd number of parts is equivalent to nonzero terminal width for every positive index. It proves a divisor-sum evaluator correct and uses certified prime factorizations of 2n to check all the individual widths in the four runs above, including both neighbors. The kernel verifies the four exact run starts and the implication from absence of an earlier exact run of 13 to a disproof of the project statement.

Lean also proves the odd-factor criterion used by the sieve and the equivalent criterion that n = ab for some 0 < a ≤ b ≤ 2a. It verifies that a packed arithmetic-progression sieve covers every possible run. Applying that verifier rules out starts of length 13 at k ≤ 1,000,000 and at 5,591,658,324 ≤ k < 5,591,723,860. The length-14 witness also rules out an exact run of 13 at its own start.

The remaining condition of the last Lean lemma is absence at 1,000,000 < k < 5,591,658,324. Both C++ programs exhaust this interval. The formalization imports the [upstream A395533 statement](https://github.com/lefttosolve2/open-math-agents/blob/546b9fb87e/statements/oeis-a395533.lean).

## Replaying the disproof with a verified Lean program

The [array sieve](Sieve.lean) marks products of nearby factors separately in each block. It tests possible starts from left to right. When it finds an unmarked row among the next 13, it can skip every start up to and including that row. Each block includes the 12 rows needed to detect runs crossing its right boundary.

[The soundness proof](SieveSound.lean) shows that every odd row is marked, that each skip excludes only impossible starts, and that a successful scan of the entire interval refutes the conjecture. The kernel accepts the conditional theorem `OMA.SRSFast.refutes_of_pass` with `propext`, `Classical.choice`, and `Quot.sound`. The compiled Lean program returns true on all starts from 1 through 5,591,723,859. Adding the start of the known 14-run gives a failing control. The Boolean value for the entire interval was evaluated by compiled Lean code. A kernel proof of that value is still outstanding.

With Lean 4.33.1 and the compiled upstream statement available in the pinned formal-conjectures environment, run the following from that environment, supplying the path to this directory.

```sh
lake env bash /path/to/srs-runs/verify-sieve.sh
```

The script checks the soundness proof, compiles the verifier, and runs both cases. The final lines are

```text
[1, 5591723860) width=262144 fuel=21332 passed=true
[5591723860, 5591723861) width=262144 fuel=2 passed=false
```

## The first exact run of 16

The first run of exactly 16 starts at **202,521,677,124**. Its immediate neighbors are rows 202,521,677,123 and 202,521,677,140. [LongRuns.lean](LongRuns.lean) gives a middle factor pair for every row in the run. The kernel also verifies that both neighboring rows have an even number of parts, using factorizations of twice their indices. Two exhaustive searches establish that the run is the first.

The [dense search](dense_runs.cpp) marks all middle-factor products in successive blocks and joins runs across the block boundaries. The [odd-index search](long_runs.cpp) uses a necessary condition for a run of length L. Starting at its first odd index, there must be at least floor(L/2) consecutive odd indices with a middle factor pair. It finds those candidates with bit operations and checks both possible starts by factoring individual integers. The odd-index scan found no run of length 17 or greater with a start below 4,000,000,000,000. This last bound comes from one search.

```sh
g++ -O3 -std=c++20 -fopenmp dense_runs.cpp -o dense_runs
g++ -O3 -std=c++20 -fopenmp long_runs.cpp -o long_runs
OMP_NUM_THREADS=4 ./dense_runs 202521677141
OMP_NUM_THREADS=4 ./long_runs 1 1000000000000 16
OMP_NUM_THREADS=4 ./long_runs 1000000000000 4000000000000 17
```

The first two commands that run a search both report `16 202521677124`. The third search prints no hits. The odd-index search takes an inclusive lower and exclusive upper bound on starting positions. It checks the end of each candidate run even when the run crosses that upper bound.

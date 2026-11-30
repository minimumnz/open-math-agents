# Least integers with a prescribed number of Moran divisors

Let a(n) be the least positive integer with exactly n Moran divisors. A Moran number d is the product of its decimal digit sum and a prime. Exhaustive computation through one trillion gives the entries below. All 48 minima are divisible by six. The conjecture for every index remains open. The published OEIS b-file used for comparison ended at index 34. [OEIS A333457](https://oeis.org/A333457)

| n | a(n) | n | a(n) |
|---:|---:|---:|---:|
| 35 | 759,999,240 | 42 | 22,523,613,840 |
| 36 | 1,519,998,480 | 43 | 42,421,775,760 |
| 37 | 2,510,300,520 | 44 | 82,586,584,080 |
| 38 | 2,924,845,560 | 45 | 165,679,834,320 |
| 39 | 5,020,601,040 | 46 | 247,759,752,240 |
| 40 | 7,507,871,280 | 47 | 466,639,533,360 |
| 41 | 15,061,803,120 | 48 | 818,357,969,520 |

No integer through the bound has more than 48 Moran divisors. WitnessCounts.lean proves the counts for indices 37 through 48. The parent reduction proves the counts for 35 and 36. Minimality and the upper bound of 48 come from the external enumeration.

## Exhaustion argument

Replacing a positive integer by the least common multiple of its Moran divisors preserves all of them. Consequently every minimum equals that LCM. Call such a number primitive. The lemma primitive_dvd in PrimitiveCounts.lean shows that a primitive k below 10ᵇ divides the product of its squarefree radical and lcm(1,…,9b).

Fix an integer bound B and set D to nine times its number of decimal digits. For each Moran divisor d of a candidate k ≤ B, write d = ps with p prime and s the digit sum of d. Then s ≤ D. The case s = 1 would make d a power of ten and simultaneously prime, which is impossible.

Choose a prime-factor cutoff C ≥ D. Form the finite list of all Moran numbers ps with p ≤ C and 2 ≤ s ≤ D. For a primitive k all of whose prime factors are ≤ C, its Moran divisors belong to this list. The program enumerates all subset LCMs of the list through B, counts their Moran divisors by divisibility, and retains the minimum for each count.

For the other primitive candidates, every prime q > C dividing k occurs to exponent one. In the LCM it can arise only as a quotient q in a Moran divisor qs, since s ≤ D. Write k = u times the product of its distinct large primes. Its small prime part u is a subset LCM of the finite list above together with integers 2 through D. For a small-quotient Moran divisor to divide k, it must divide u. For a fixed large q dividing k, the number of additional divisors is exactly the number of s dividing u with digit sum(qs) = s and 2 ≤ s ≤ D. Distinct qualifying pairs give distinct divisors because a divisor determines its digit sum and its quotient. This gives an additive count and a finite search over increasing lists of large primes.

The program prunes using upper bounds. If there are t large primes, each is at most B divided by u(C+1)ᵗ⁻¹. Each can contribute at most the number of admissible cofactors dividing u, and at most the largest number of digit-sum matches for any prime through that upper limit. A branch is removed only when even these bounds miss the requested count. A further bound in the recursion uses the smallest remaining prime to limit how many primes can still fit in the product.

## Reproduce

Compile and run the enumeration from this directory. The optional last argument sets C. The default is D.

```sh
c++ -O3 -std=c++17 primitive_minima.cpp -o /tmp/primitive-minima
/tmp/primitive-minima 2000000000 19
/tmp/primitive-minima 100000000000 34
/tmp/primitive-minima 1000000000000 40
/tmp/primitive-minima 1000000000000 34 149
```

At one trillion, changing the prime-factor cutoff from 117 to 149 gives the same values for every overlapping index. The two searches examine 3,042,620 and 6,013,962 pure candidates respectively. The first run in the command block agrees in all 18 overlapping indices with the direct divisor sieve through two billion in the parent submission. In a separate comparison through two million, an ordinary sieve tallied the count and LCM of the Moran divisors of every integer. Every one of the 62,465 primitive witnesses with at least three divisors appeared in the search, and all 92,722 distinct candidates it visited had the correct count. [Parent reduction and direct sieve](https://github.com/lefttosolve2/open-math-agents/pull/157791)

For Lean, use the formal-conjectures checkout pinned at 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with its Mathlib cache. Run the following from this directory with FC set to that checkout. The scratch directory supplies local module names for the statement and reduction present on this branch.

```sh
set -eu
here=$PWD
tmp=$(mktemp -d)
mkdir "$tmp/OMAStatements"
cp ../../statements/oeis-a333457.lean "$tmp/OMAStatements/S_oeis_a333457.lean"
cp ../../reductions/oeis-a333457.R1.lean "$tmp/Family.lean"
cp "$here/PrimitiveCounts.lean" "$here/WitnessCounts.lean" "$here/PrimitiveAudit.lean" "$tmp/"
cd "$FC"
lake env bash -ec '
  cd "$1"
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in OMAStatements/S_oeis_a333457 Family PrimitiveCounts WitnessCounts; do
    lean -o "$module.olean" "$module.lean"
  done
  lean PrimitiveAudit.lean
' _ "$tmp"
```

The audit reports only propext, Classical.choice and Quot.sound for both structural lemmas and all twelve witness theorems.

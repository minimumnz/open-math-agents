# Antihydra odd runs and finite continuations

For the orbit starting at 8, write C(n) for three times the number of terms equal to 3 modulo 4 before cutoff n, minus the number of odd terms before n. The open hypothesis asks whether C(n) is nonnegative at every even cutoff, meaning a cutoff whose orbit value is even.

Lean proves the following results with the pinned Left to Solve toolchain.

- At an even cutoff, C(n) is exactly twice the number of terms equal to 2 modulo 8, plus the number equal to 14 modulo 16, minus the number equal to 1 modulo 16. This identity gives two separate frequency estimates sufficient for the infinite-orbit claim. Both estimates hold at every cutoff from 3 through 131075. [Exact identity](Residue.lean) · [Finite frequency bounds](Frequencies.lean) · [Proposed reduction](https://github.com/minimumnz/open-math-agents/commit/4b9693ed96d3755f2b3232406d124e35f92d01f7)
- A completed odd run of length r changes C by 3−r. Every even cutoff is accounted for by the run decomposition, so the full hypothesis is equivalent to a mean length of at most three for the odd runs completed at each even cutoff. [Odd and even runs](Excursion.lean) · [Coverage and equivalence](RunCriterion.lean)
- The orbit has C(131072) = 32747. Each subsequent step can decrease C by at most one. Together with the direct prefix check, this proves C(n) ≥ 0 at every cutoff through 163819. [Exact balance](SeedEight.lean) · [Extended prefix](Reserve.lean)
- For every nonnegative integer k, take all 2^k starts of the form 8 + 2^131073 q with 0 ≤ q < 2^k. They share the observed prefix of parity bits. The fraction with a negative balance at **any even cutoff** from 131072 to 131072+k inclusive is at most (3/4)^32747. For the last cutoff alone, the bound gains a factor of (31/32)^k. These are deterministic counting bounds over the specified starts. The conjecture for the particular start 8 and unbounded time remains open. [All cutoffs in the interval](MaximalSeed.lean) · [Final cutoff](SeedEight.lean)
- In the counting argument, two extensions of a given prefix have opposite next parities. The potential is (4/3) raised to the negative balance, multiplied by 1 at an even endpoint and 15/16 at an odd endpoint. Its average over the two extensions is at most 31/32 times its previous value. Stopping at the first negative balance at an even cutoff yields the uniform bound. [Two-extension inequality](OrbitLaw.lean) · [Maximal inequality](FirstHit.lean)
- An independent shorter proof of the original finite counting step uses the exact evolution of the high bits over 128-step blocks. It covers all cutoffs through 131072, including the required 100000. The local project checker accepted it in 46.99 seconds. Counted size fell from 239267 to 3720 characters. [Standalone proof](https://github.com/minimumnz/open-math-agents/commit/85f29f80d6e777a1afa85c1013007145a796f2d4)

## Building the research modules

Use the Lean and Mathlib versions pinned by the project's formal-conjectures checkout. Start a shell through its lake env, switch to this directory, add the directory to LEAN_PATH, and run the following loop.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
for unit in Finite Blocks Blocks16 CountTransfer SwitchBound Frequencies Excursion RunCriterion Residue OrbitLaw DyadicBound FirstHit Terminal SeedEight MaximalSeed Reserve
do
  lean -o "$unit.olean" "$unit.lean" || exit 1
done
```

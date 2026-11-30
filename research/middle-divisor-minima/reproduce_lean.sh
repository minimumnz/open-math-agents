#!/usr/bin/env bash
# Rebuild the unconditional middle-divisor theorems against the project toolchain.
set -euo pipefail
if [[ $# != 1 ]]; then
  echo "Usage: bash reproduce_lean.sh /path/to/project/formal-conjectures" >&2
  exit 2
fi
fc_dir=$(cd -- "$1" && pwd)
source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
repo_dir=$(git -C "$source_dir" rev-parse --show-toplevel)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
mkdir -p "$build_dir/OMAStatements" "$build_dir/OMAReductions"
cp "$repo_dir/statements/oeis-a354385.lean" "$build_dir/OMAStatements/S_oeis_a354385.lean"
cp "$repo_dir/reductions/oeis-a354385.R1.lean" "$build_dir/OMAReductions/R_oeis_a354385_R1.lean"
cp "$repo_dir/reductions/Mills.exists-prime.R1.lean" "$build_dir/OMAReductions/R_Mills_exists_prime_R1.lean"
cp "$repo_dir/proofs/Mills.exists-prime.R1.H1.lean" "$build_dir/MillsGap.lean"
cp "$source_dir/PrimeWindows.lean" "$source_dir/Growth.lean" "$source_dir/FullGrowth.lean" "$source_dir/PrimePairBounds.lean" "$build_dir/"
cat >> "$build_dir/FullGrowth.lean" <<'LEAN'
#print axioms MiddleDivisorMinima.eventual_cube_primes
#print axioms MiddleDivisorMinima.growth_of_minima
#print axioms MiddleDivisorMinima.eventual_support
#print axioms MiddleDivisorMinima.sparse_replacement
#print axioms MiddleDivisorMinima.three_prime_replacement
LEAN
cat >> "$build_dir/PrimePairBounds.lean" <<'LEAN'
#print axioms MiddleDivisorMinima.pair_representative
#print axioms MiddleDivisorMinima.pair_bound_for_minima
LEAN
cd "$fc_dir"
lake build FormalConjectures.Wikipedia.Mills
lake env bash -euo pipefail -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  for module in OMAStatements/S_oeis_a354385 OMAReductions/R_Mills_exists_prime_R1 OMAReductions/R_oeis_a354385_R1 MillsGap PrimeWindows Growth; do
    lean -o "$module.olean" "$module.lean"
  done
  lean -o FullGrowth.olean FullGrowth.lean
  lean PrimePairBounds.lean
' _ "$build_dir"

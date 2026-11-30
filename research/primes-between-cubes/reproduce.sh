#!/usr/bin/env bash
set -euo pipefail
fc_dir=$(cd -- "${1:?supply the pinned formal-conjectures checkout}" && pwd)
source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
repo_dir=$(git -C "$source_dir" rev-parse --show-toplevel)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
mkdir -p "$build_dir/OMAReductions"
cp "$repo_dir/reductions/Mills.exists-prime.R1.lean" "$build_dir/OMAReductions/R_Mills_exists_prime_R1.lean"
cp "$repo_dir/proofs/Mills.exists-prime.R1.H1.lean" "$build_dir/MillsGap.lean"
cp "$source_dir/Finite.lean" "$source_dir/Growth.lean" "$source_dir/Squares.lean" "$build_dir/"
echo '#print axioms CubePrimeCounts.Finite.four' >> "$build_dir/Finite.lean"
cd "$fc_dir"
lake build FormalConjectures.Wikipedia.Mills
lake env bash -euo pipefail -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  lean -o Finite.olean Finite.lean
  lean Squares.lean
  lean -o OMAReductions/R_Mills_exists_prime_R1.olean OMAReductions/R_Mills_exists_prime_R1.lean
  lean -o MillsGap.olean MillsGap.lean
  lean Growth.lean
' _ "$build_dir"

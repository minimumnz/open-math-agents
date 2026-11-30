#!/usr/bin/env bash
# Run the three independent search implementations and compare all overlaps.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
for program in factor_pairs prime_exponents square_roots; do
  g++ -std=c++17 -O3 -Wall -Wextra -fopenmp "$src/$program.cpp" -o "$work/$program"
done
"$work/factor_pairs" 1000000000000 > "$work/pairs"
"$work/prime_exponents" 1000000000000 31 > "$work/mixed"
"$work/prime_exponents" 100000000000000 128 > "$work/high"
"$work/square_roots" 100000000 > "$work/roots"
"$work/prime_exponents" 10000000000000000 31 squares > "$work/squares"
python3 "$src/combine.py" "$work/pairs" "$work/mixed" "$work/high" "$work/roots" "$work/squares" > "$work/terms.tsv"
diff -u "$src/terms.tsv" "$work/terms.tsv"
wc -l "$work/terms.tsv"

#!/usr/bin/env bash
# Run from the pinned formal-conjectures checkout with the upstream
# OMAStatements.S_oeis_a395533 module on LEAN_PATH.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lean -R "$src" -o "$build/Sieve.olean" -c "$build/Sieve.c" "$src/Sieve.lean"
lean -R "$src" -o "$build/Rows.olean" "$src/Rows.lean"
lean -R "$src" -o "$build/SieveSound.olean" "$src/SieveSound.lean"
lean -R "$src" -o "$build/LongRuns.olean" "$src/LongRuns.lean"
printf '%s\n' 'import SieveSound' 'import LongRuns' '#print axioms OMA.SRSLongRuns.start_16' '#print axioms OMA.SRSFast.refutes_of_pass' > "$build/Audit.lean"
lean -R "$build" "$build/Audit.lean"
lean -R "$src" -c "$build/Verify.c" "$src/Verify.lean"
leanc -O3 -o "$build/verify" "$build/Sieve.c" "$build/Verify.c"
"$build/verify"
if "$build/verify" 5591723860 5591723861 262144; then
  echo 'The control unexpectedly passed.' >&2
  exit 1
else
  code=$?
  [[ $code == 1 ]] || exit "$code"
fi

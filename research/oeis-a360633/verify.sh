#!/usr/bin/env bash
# FC points to the pinned formal-conjectures checkout with its Mathlib cache.
set -euo pipefail
: "${FC:?Set FC to the pinned formal-conjectures checkout}"
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/OMAStatements" "$work/OMAReductions"
cp "$root/statements/oeis-a360633.lean" "$work/OMAStatements/S_oeis_a360633.lean"
cp "$root/reductions/oeis-a360633.R2.lean" "$work/OMAReductions/R_oeis_a360633_R2.lean"
cp "$here"/{Growth,Ratios,Audit}.lean "$work/"
(cd "$FC"; lake env bash -ec '
  cd "$1"
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in OMAStatements/S_oeis_a360633 OMAReductions/R_oeis_a360633_R2 Growth Ratios; do
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$module.olean" "$module.lean"
  done
  lean Audit.lean
' _ "$work")

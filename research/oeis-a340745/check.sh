#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "${1:?pass the path to the pinned formal-conjectures checkout with its Mathlib cache}" && pwd)
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cp -r "$src"/{*.py,*.lean,OMAReductions,OMAStatements} "$scratch"
cd "$scratch"
python3 certificate.py 12000 80 11000 200 > cert80.log
tail -1 cert80.log
python3 verify.py
python3 integer_check.py
cmp IntegerCertificate.lean "$src/IntegerCertificate.lean"
cd "$fc"
lake env bash -eu -o pipefail -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  for mod in OMAStatements/S_oeis_a340745 OMAReductions/R_oeis_a340745_R1 Analytic Sparse ArithmeticReduction IntegerCertificate CertifiedRange ExponentialAnchor; do
    lean -o "$mod.olean" "$mod.lean"
  done
' _ "$scratch"

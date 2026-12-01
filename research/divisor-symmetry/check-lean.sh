#!/usr/bin/env bash
set -euo pipefail
: "${OMA_FC:?Set OMA_FC to the built formal-conjectures checkout}"
fc=$(cd "$OMA_FC" && pwd)
dir=$(cd "$(dirname "$0")" && pwd)
base=$(git -C "$dir" rev-parse --show-toplevel)
want=9097e2f90e66d2f6244209cb1c07f7120d17ec53
[[ $(git -C "$fc" rev-parse HEAD) == "$want" ]] || { echo "Expected formal-conjectures at $want" >&2; exit 1; }
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
mkdir "$scratch/OMAStatements"
git -C "$base" show 36a041b3e7f468d3f31bfc715db6fed494db4ae2:statements/oeis-a093492.lean > "$scratch/OMAStatements/S_oeis_a093492.lean"
cp "$dir/Witnesses.lean" "$scratch/"
cd "$fc"
lake env bash -c '
    set -euo pipefail
    cd "$1"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    lean -o OMAStatements/S_oeis_a093492.olean OMAStatements/S_oeis_a093492.lean
    lean Witnesses.lean | tee axioms.log
' _ "$scratch"
python3 - "$scratch/axioms.log" <<'PYTHON'
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text()
reports = re.findall(r"'(DivisorSymmetryWitnesses\.radius_\w+)' depends on axioms: \[([^\]]*)\]", log)
if not reports:
    sys.exit("Missing witness axiom report")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for theorem, axioms in reports:
    extra = {a.strip() for a in axioms.split(",")} - allowed
    if extra:
        sys.exit(f"Unexpected axioms in {theorem}: {extra}")
PYTHON

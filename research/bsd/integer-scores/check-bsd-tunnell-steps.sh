#!/usr/bin/env bash
# Run after check-bsd-sampling.sh and bsd-tunnell-assembly.py.
set -eu
here=$(cd -- "$(dirname -- "$0")" && pwd)
repo=$(git -C "${1:-$here/oma-codex}" rev-parse --show-toplevel)
project=${OMA_FC:-"$repo/.oma/formal-conjectures"}
build=${BSD_BUILD_DIR:-"$repo/.oma/research/bsd-euler"}
name=R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1
src="$build/tunnell-step-src"
mkdir -p "$src/OMAReductions" "$build/OMAReductions"
cp "$here/BSDTunnellStepReduction.lean" "$src/OMAReductions/$name.lean"
cd "$project"
compile() {
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean -j2 "$@"' _ "$build" "$@"
}
compile --root="$src" -o "$build/OMAReductions/$name.olean" "$src/OMAReductions/$name.lean"
for module in BSDTunnellStepGeometry BSDTunnellSubmissionSteps BSDTunnellStepNormalization; do
  compile --root="$here" -o "$build/$module.olean" "$here/$module.lean"
done
cat > "$src/AuditTunnellSteps.lean" <<'LEAN'
import BSDTunnellSubmissionSteps

/-! Audit the four hypotheses of the submission reduction. -/
#print axioms BSDNormalizationForEuler.normalization
#print axioms BSDTunnellSubmissionSteps.even_vanishing
#print axioms BSDTunnellSubmissionSteps.odd_vanishing
LEAN
cat > "$src/AuditTunnellGeometry.lean" <<'LEAN'
import BSDTunnellStepGeometry

/-! Audit the standalone geometry proof. -/
#print axioms OMA.solution
LEAN
cat > "$src/AuditTunnellNormalization.lean" <<'LEAN'
import BSDTunnellStepNormalization

/-! Audit the standalone normalization proof. -/
#print axioms OMA.solution
LEAN
compile "$src/AuditTunnellNormalization.lean" > "$src/normalization-audit.txt"
compile "$src/AuditTunnellSteps.lean" > "$src/audit.txt"
compile "$src/AuditTunnellGeometry.lean" >> "$src/audit.txt"
cat "$src/audit.txt" "$src/normalization-audit.txt"
python3 - "$src/audit.txt" "$src/normalization-audit.txt" <<'PY'
import re
import sys
from pathlib import Path
expected = {
    "BSDNormalizationForEuler.normalization",
    "BSDTunnellSubmissionSteps.even_vanishing",
    "BSDTunnellSubmissionSteps.odd_vanishing",
    "OMA.solution",
}
matches = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", Path(sys.argv[1]).read_text())
assert {name for name, _ in matches} == expected
standalone = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", Path(sys.argv[2]).read_text())
assert [name for name, _ in standalone] == ["OMA.solution"]
assert all(set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"} for _, axioms in matches + standalone)
PY

#!/usr/bin/env bash
# Rebuild the integer criterion using a Left to Solve checkout and its pinned Lean project.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
repo=$(git -C "${1:-$here/oma-codex}" rev-parse --show-toplevel)
project=${OMA_FC:-"$repo/.oma/formal-conjectures"}
build=${BSD_BUILD_DIR:-"$repo/.oma/research/bsd-euler"}
mkdir -p "$build/OMAReductions"
cd "$project"

run_lean() {
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"' _ "$build" "$@"
}
compile() {
  local directory=$1 name=$2
  run_lean --root="$directory" -o "$build/$name.olean" "$directory/$name.lean"
}
compile_blob() {
  local name=$1 blob=$2
  git -C "$repo" cat-file blob "$blob" > "$build/$name.lean"
  compile "$build" "$name"
}

if [[ ${2:-} != --reuse-euler ]]; then
  lake build FormalConjectures.Millennium.BSD
  compile_blob OMAReductions/R_WeierstrassCurve_Affine_Rat_weakBSD_R1 541c38008b3e3687f1f6ce2673073e7bf48e4b83
  compile_blob OMAReductions/R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1 5b6f36d207ec2e21b0a4b7fe4e8d96228be4ee69
  compile_blob BSDAbsoluteConvergence d2a2e046bc82bc8631d395689dc17d3f73e690a9
  compile "$here" BSDEulerInverse
fi

for module in BSDRankSampling BSDNewtonSampling BSDScoreWeights BSDEulerSampling; do
  compile "$here" "$module"
done

# The CM library imports the merged Mordell-Weil development without its submission wrapper.
git -C "$repo" cat-file blob 86006b98cb8ae9d4ade51748b3dcf14fca6f9132 |
  sed -e '1c\import FormalConjectures.Millennium.BSD\nimport Mathlib' \
      -e '/^theorem OMA\.solution/,$d' > "$build/OMAMW.lean"
compile "$build" OMAMW

cm_source="$build/BSDCongruentContinuation.lean"
cm_blob=ac9599a33ca20ab28e2c3e231d3e993fad78ac96
cm_commit=6ef4226e97685eee745ff823cd23ea03ea81dc7b
if [[ ! -f "$cm_source" ]] || [[ $(git hash-object "$cm_source") != "$cm_blob" ]]; then
  cm_download=$(mktemp "$build/.congruent-continuation.XXXXXX")
  trap 'rm -f "$cm_download"' EXIT
  curl --fail --silent --show-error --location \
    "https://raw.githubusercontent.com/rorcores/open-math-agents/$cm_commit/special-cases/hasseWeil_twists.lean" \
    -o "$cm_download"
  [[ $(git hash-object "$cm_download") == "$cm_blob" ]]
  mv -- "$cm_download" "$cm_source"
fi
compile "$build" BSDCongruentContinuation
compile "$here" BSDCongruentSampling
for module in BSDTwoIsogenyTrace BSDTwoIsogenyRank BSDTwoIsogenyDescent BSDConductor32; do
  compile "$here" "$module"
done

cat > "$build/BSDSamplingAxioms.lean" <<'LEAN'
import BSDCongruentSampling
import BSDConductor32
import BSDTwoIsogenyDescent

/-! Audit of the integer criterion and the two curves of conductor 32. -/

#print axioms BSDRankSampling.weakBSD_iff_integer_scores
#print axioms BSDRankSampling.weakBSD_iff_descent_scores
#print axioms BSDRankSampling.congruent_weakBSD_iff_descent_scores
#print axioms BSDRankSampling.twist_weakBSD_iff_descent_scores
#print axioms BSDRankSampling.eight_base_curves_descent_scores
#print axioms BSDTwoIsogeny.two_isogeny_rank_zero_iff
#print axioms BSDTwoIsogeny.weakBSD_32a1
#print axioms BSDTwoIsogeny.weakBSD_32a2
#print axioms BSDTwoIsogeny.weakBSD_class32a
LEAN
run_lean "$build/BSDSamplingAxioms.lean"

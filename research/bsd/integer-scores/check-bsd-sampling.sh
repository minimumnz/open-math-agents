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
compile_blob OMAReductions/R_WeierstrassCurve_Affine_NumberField_weakBSD_R1 769113a06c76ecbf0c18dc473018c8b17a3ad842
compile "$here" BSDFiniteEuler
compile "$here" BSDModelInvariance
compile "$here" BSDPrimitiveModels

cm_source="$build/BSDCongruentContinuation.lean"
cm_blob=c670727fa4ee68b5b9fcde4f2137c1c598ee8160
cm_commit=c662f6cd79f33a1b2e2cf0f1244ebceb2b19bc21
if [[ ! -f "$cm_source" ]] || [[ $(git hash-object "$cm_source") != "$cm_blob" ]]; then
  cm_download=$(mktemp "$build/.congruent-continuation.XXXXXX")
  trap 'rm -f "$cm_download"' EXIT
  curl --fail --silent --show-error --location \
    "https://raw.githubusercontent.com/rorcores/open-math-agents/$cm_commit/special-cases/congruent_rootNumbers.lean" \
    -o "$cm_download"
  [[ $(git hash-object "$cm_download") == "$cm_blob" ]]
  mv -- "$cm_download" "$cm_source"
fi
compile "$build" BSDCongruentContinuation
compile "$here" BSDCongruentSampling
compile "$here" BSDLocalPrefixes
compile "$here" BSDPairingCounts
compile "$here" BSDQuarticDescent
compile "$here" BSDCongruentDescent
compile "$here" BSDPrimeDescent
compile "$here" BSDCentralCertificate
lake build FormalConjectures.Wikipedia.CongruentNumber
compile "$here" BSDTunnellParity
for module in BSDTwoIsogenyTrace BSDTwoIsogenyRank BSDTwoIsogenyDescent BSDConductor32; do
  compile "$here" "$module"
done

compile "$here" BSDGoodTraces
compile "$here" BSDTwoIsogenyMap
compile "$here" BSDMarkedPartners
compile "$here" BSDWeilTheta
compile "$here" BSDPrimaryTheta
compile "$here" BSDManinTwists
compile "$here" BSDManinParityData
compile "$here" BSDAntisymmetricPeriods
compile "$here" BSDPrimeGauss
compile "$here" BSDPrimeAbel

# rorcores's prime-family file contains the CM library already built above.
# Compile its new material against that library so both developments share declarations.
family_src="$build/weakBSD_infinite_family.lean"
family_blob=b0da3a91d3f8bd8cebdf4d9819f1892fe3f61129
family_commit=b8f88fa51004ff6481f3f871da16cf01837980fd
if [[ ! -f "$family_src" ]] || [[ $(git hash-object "$family_src") != "$family_blob" ]]; then
  family_download=$(mktemp "$build/.prime-family.XXXXXX")
  trap 'rm -f "$family_download"' EXIT
  curl --fail --silent --show-error --location \
    "https://raw.githubusercontent.com/rorcores/open-math-agents/$family_commit/special-cases/weakBSD_infinite_family.lean" \
    -o "$family_download"
  [[ $(git hash-object "$family_download") == "$family_blob" ]]
  mv "$family_download" "$family_src"
  trap - EXIT
fi
{
  echo 'import BSDCongruentContinuation'
  sed -n '/^namespace OMARK$/,$p' "$family_src"
} > "$build/BSDPrimeFamilyExtension.lean"
compile "$build" BSDPrimeFamilyExtension
compile "$here" BSDInfinitePartners
for module in BSDExplicitCusps BSDCuspWords BSDCuspTwist BSDCentralVanishing BSDRankTwoPoints BSDRankTwoDescent BSDSecondMellin BSDSecondCertificate BSDSecondIntegral BSDRankTwoModels BSDMellinVariation BSDCongruentVariation BSDRealZeros BSDPrimePairBinary BSDPrimePairTernary BSDPeriodMatrices BSDCuspAction BSDPeriodResidues BSDReflectedCusps BSDPrimeQuadrants BSDSemiprimeCuspSum BSDHeckeCusps BSDCharacterQuadrants BSDSemiprimeCharacters BSDDoubleBirch BSDSemiprimeCentral BSDSemiprimeDual BSDSemiprimeRank BSDSemiprimeModels BSDEighthTranslate BSDCuspEvaluator BSDIteratedBirch BSDEvenTwistMellin BSDCentralValueAlgorithm; do
  compile "$here" "$module"
done

# Pinned reduction submitted to the shared project in PR 144303.
compile_blob OMAReductions/R_WeierstrassCurve_Affine_Rat_weakBSD_R3 e8ec883f34c9daa37f6414ef1690e14896ac0463
compile_blob OMAReductions/R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2 bfde284f7ef762c1b13e82d03483289a868d1cc6
reduction=WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1
module=R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1
source_file="$build/OMAReductions/$module.lean"
if [[ ! -f "$source_file" ]] || [[ $(git hash-object "$source_file") != 0e56029c8ab319b69b97fc86876264a127554155 ]]; then
  curl -fsSL "https://raw.githubusercontent.com/minimumnz/open-math-agents/89792a56cb8ece1aa37dcafaca3e684020a7c635/reductions/$reduction.lean" -o "$source_file"
  [[ $(git hash-object "$source_file") == 0e56029c8ab319b69b97fc86876264a127554155 ]]
fi
compile "$build" "OMAReductions/$module"
compile "$here" BSDCentralReductionCertificate

# Reuse rorcores's two-prime descents. The source includes the earlier CM
# development, so compile the OMARS sections against the existing shared library.
rank_source="$build/weakBSD_congruent.lean"
if [[ ! -f "$rank_source" ]] || [[ $(git hash-object "$rank_source") != 3a0a16c5bd7d2454e5b159426d7f262cd804c0ae ]]; then
  curl -fsSL "https://raw.githubusercontent.com/rorcores/open-math-agents/f88264f50a127edf8e87cf724df746c57f1ca045/special-cases/weakBSD_congruent.lean" -o "$rank_source"
  [[ $(git hash-object "$rank_source") == 3a0a16c5bd7d2454e5b159426d7f262cd804c0ae ]]
fi
python3 - "$rank_source" "$build/BSDDescentFamilies.lean" <<'PYTHON'
from pathlib import Path
import sys
lines = Path(sys.argv[1]).read_text().splitlines()
first = lines.index('namespace OMARS')
last = max(i for i, line in enumerate(lines) if line == 'end OMARS')
Path(sys.argv[2]).write_text('import BSDPrimeFamilyExtension\n\n' + '\n'.join(lines[first:last+1]) + '\n')
PYTHON
compile "$build" BSDDescentFamilies
compile "$here" BSDEvenSemiprimeChecks
compile "$here" BSDQuarticInfinite8
compile "$here" BSDTriangleRankZero
compile "$here" BSDTriangleSymbol
compile "$here" BSDJacobiPeriods
compile "$here" BSDEighthReciprocity
compile "$here" BSDSplitHecke
compile "$here" BSDEvenPrimeFamily
compile "$here" BSDFivePairQuadrant
compile "$here" BSDFivePairHecke
compile "$here" BSDFivePairFamily
compile "$here" BSDMixedPairFamily
compile "$here" BSDOddPairQuadrant
compile "$here" BSDOddPairHecke
compile "$here" BSDOddPairFamily
compile "$here" BSDTwistDivisibility
compile "$here" BSDCertificateDivisibility
compile "$here" BSDImaginaryDivisibility
compile "$here" BSDNormalizedTwists
compile "$here" BSDCentralMagnitude
# Compile the two published reductions and the even period proof as isolated
# Lean modules. Mark the two integer interval constructions noncomputable
# because Mathlib's imported order instance has no generated code at this pin.
compile_tunnell_reduction() {
  local name=$1 blob=$2
  git -C "$repo" cat-file blob "$blob" |
    awk 'BEGIN {print "module"} /^import / {print "public " $0; next} !started {print "@[expose] public section"; started=1} {print}' > "$build/$name.lean"
  compile "$build" "$name"
}
compile_tunnell_reduction OMAReductions/R_CongruentNumber_Tunnell_even_R1 79638a1ba056eddc686b50350a94523e07c8a408
compile_tunnell_reduction OMAReductions/R_CongruentNumber_Tunnell_even_R1_H2_R1 eec4e6d2b295d74d27fa5d4286f594ac66e25007
compile_tunnell_leaf() {
  local name=$1 blob=$2 target=$3
  {
    git -C "$repo" cat-file blob "$blob" |
      awk 'BEGIN {print "module"} /^import / {print "public " $0; next} /^def (indices|quatShell) \(/ {print "noncomputable " $0; next} {print}'
    echo
    echo "public theorem VerifiedCW.$name : $target := OMA.solution"
  } > "$build/$name.lean"
  compile "$build" "$name"
}
compile_tunnell_leaf CW_T_R1_H2_R1_H1 74b8e6debf57f1b92f5189debe9c6b25a4be87f7 OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1.H1
compile_tunnell_reduction OMAReductions/R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1 5450c679a378926ebd56e5fe40d59c5193621da9
compile_tunnell_leaf CW_T_R1_H2_R1_H2_R1_H1 1ba27772780a1bdff46bd88eb38da5ad8fbf107e OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1.H1
compile "$here" BSDOddCharacter
compile "$here" BSDTunnellWeights
compile "$here" BSDTunnellEuler
compile "$here" BSDTunnellPeriods

python3 "$here/bsd-level32-weil.py"
python3 "$here/bsd-234446-theta-sign.py"

cat > "$build/BSDSamplingAxioms.lean" <<'LEAN'
import BSDCongruentSampling
import BSDConductor32
import BSDTwoIsogenyDescent
import BSDLocalPrefixes
import BSDPairingCounts
import BSDCongruentDescent
import BSDCentralCertificate
import BSDTunnellParity
import BSDPrimitiveModels
import BSDGoodTraces
import BSDMarkedPartners
import BSDPrimaryTheta
import BSDManinTwists
import BSDAntisymmetricPeriods
import BSDPrimeAbel
import BSDInfinitePartners
import BSDCentralVanishing
import BSDRankTwoDescent
import BSDRankTwoModels
import BSDCongruentVariation
import BSDRealZeros
import BSDPrimePairTernary
import BSDSemiprimeCentral
import BSDSemiprimeDual
import BSDSemiprimeModels
import BSDCentralValueAlgorithm
import BSDCentralReductionCertificate
import BSDEvenSemiprimeChecks
import BSDTriangleRankZero
import BSDTriangleSymbol
import BSDEvenPrimeFamily
import BSDFivePairFamily
import BSDMixedPairFamily
import BSDOddPairFamily
import BSDNormalizedTwists
import BSDCentralMagnitude
import BSDTunnellPeriods
import BSDTunnellWeights

/-! Audit of the weak BSD criteria, transfer theorems and explicit curves. -/

#print axioms BSDRankSampling.weakBSD_iff_integer_scores
#print axioms BSDRankSampling.weakBSD_iff_descent_scores
#print axioms BSDRankSampling.congruent_weakBSD_iff_descent_scores
#print axioms BSDRankSampling.twist_weakBSD_iff_descent_scores
#print axioms BSDRankSampling.eight_base_curves_descent_scores
#print axioms BSDTwoIsogeny.two_isogeny_rank_zero_iff
#print axioms BSDTwoIsogeny.weakBSD_32a1
#print axioms BSDTwoIsogeny.weakBSD_32a2
#print axioms BSDTwoIsogeny.weakBSD_class32a
#print axioms BSDLocalPrefixes.positive_rank_same_prefix
#print axioms BSDLocalPrefixes.positive_rank_same_scores
#print axioms BSDLocalPrefixes.no_rank_certificate_at_E1
#print axioms BSDLocalPrefixes.prime_twists_same_prefix
#print axioms BSDLocalPrefixes.positive_rank_central_zero_same_prefix
#print axioms BSDLocalPrefixes.positive_rank_C5_C6_C7
#print axioms BSDLocalPrefixes.base_central_nonzero
#print axioms BSDLocalPrefixes.no_central_nonvanishing_certificate_at_E1
#print axioms BSDPairingCounts.nonsingular_count
#print axioms BSDPairingCounts.singular_nonzero_count
#print axioms BSDPairingCounts.card_torsion_of_halving
#print axioms BSDPairingCounts.splitting_factor
#print axioms BSDQuarticDescent.x_class_supported
#print axioms BSDQuarticDescent.small_dual_x_classes
#print axioms BSDCongruentDescent.ranks_C3_C6
#print axioms BSDCongruentDescent.weakBSD_C3_C6
#print axioms BSDCongruentDescent.ranks_C5_C7
#print axioms BSDCongruentDescent.weakBSD_C5_C7
#print axioms BSDCongruentDescent.weakBSD_small_congruent_curves
#print axioms BSDCongruentDescent.rank_bound_of_dual_classes
#print axioms BSDPrimeDescent.rank_zero_prime_three
#print axioms BSDPrimeDescent.rank_le_one_prime_five_seven
#print axioms BSDCentralCertificate.lowerHorner_sound
#print axioms BSDCentralCertificate.weakBSD_of_certificate
#print axioms BSDCentralCertificate.weakBSD_prime_three_le_100
#print axioms BSDTunnellParity.binaryFiber_card
#print axioms BSDTunnellParity.signedTernary_odd
#print axioms BSDTunnellParity.triple_count_mod_eight
#print axioms BSDTunnellParity.upstream_counts_ne
#print axioms BSDTunnellParity.weakBSD_of_tunnell_vanishing
#print axioms BSDFiniteEuler.local_ne_zero
#print axioms BSDFiniteEuler.LSeries_mul_multiplier
#print axioms BSDFiniteEuler.transfer
#print axioms BSDFiniteEuler.weakBSD_iff_of_cofinite_localPoly
#print axioms BSDModelInvariance.localPolynomial_change
#print axioms BSDModelInvariance.LFunction_change
#print axioms BSDModelInvariance.weakBSD_change
#print axioms BSDPrimitiveModels.exists_primitiveShort
#print axioms BSDPrimitiveModels.primitiveShort_unique
#print axioms BSDPrimitiveModels.weakBSD_iff_primitiveShort
#print axioms BSDGoodTraces.localPoly_eq_of_good_counts
#print axioms BSDGoodTraces.two_isogeny_cofinite
#print axioms BSDGoodTraces.weakBSD_two_isogeny_rank_zero
#print axioms BSDTwoIsogenyMap.phi_add
#print axioms BSDTwoIsogenyMap.rank_eq
#print axioms BSDTwoIsogenyMap.weakBSD_two_isogeny
#print axioms BSDMarkedPartners.dual_elliptic
#print axioms BSDMarkedPartners.marked_of_point
#print axioms BSDMarkedPartners.weakBSD_at_point
#print axioms BSDMarkedPartners.weakBSD_at_two_torsion
#print axioms BSDMarkedPartners.congruent_partners
#print axioms BSDMarkedPartners.thirty_partners
#print axioms BSDWeilTheta.harmonic_inversion
#print axioms BSDWeilTheta.split_fourier
#print axioms BSDWeilTheta.component_S
#print axioms BSDWeilTheta.component_T
#print axioms BSDWeilTheta.component_congr
#print axioms BSDWeilTheta.component_neg
#print axioms BSDPrimaryTheta.primary_iff
#print axioms BSDPrimaryTheta.coeff_eq_primary
#print axioms BSDPrimaryTheta.hasSum_LFunction
#print axioms BSDPrimaryTheta.hasSum_primary_vector
#print axioms BSDManinTwists.eval_zero
#print axioms BSDManinTwists.vanishing41
#print axioms BSDManinTwists.vanishing65
#print axioms BSDManinTwists.multiple11
#print axioms BSDManinTwists.multiple19
#print axioms BSDManinTwists.multiple43
#print axioms BSDManinTwists.multiple59
#print axioms BSDManinTwists.multiple67
#print axioms BSDManinTwists.multiple83
#print axioms BSDAntisymmetricPeriods.reflect_edge
#print axioms BSDAntisymmetricPeriods.good_edge
#print axioms BSDAntisymmetricPeriods.odd_difference
#print axioms BSDAntisymmetricPeriods.odd_halfSum
#print axioms BSDAntisymmetricPeriods.signedSum_eq_halfSum
#print axioms BSDAntisymmetricPeriods.signedSum_ne_zero
#print axioms BSDPrimeGauss.gauss_ne_zero
#print axioms BSDPrimeGauss.transform
#print axioms BSDPrimeGauss.coeff
#print axioms BSDPrimeGauss.finite_abel
#print axioms BSDPrimeAbel.continuation
#print axioms BSDPrimeAbel.abel_limit
#print axioms BSDPrimeAbel.central_eq_periods
#print axioms BSDPrimeAbel.canonical_three_ne_zero
#print axioms BSDPrimeAbel.weakBSD_of_periods
#print axioms OMAINF.weakBSD_congruent
#print axioms OMAINF.weakBSD_companion
#print axioms OMAINF.infinite_weakBSD
#print axioms BSDInfinitePartners.four_models
#print axioms BSDInfinitePartners.infinite_parameters
#print axioms BSDPrimeAbel.even_theta
#print axioms BSDPrimeAbel.continuation_even
#print axioms BSDExplicitCusps.word_good
#print axioms BSDExplicitCusps.points41
#print axioms BSDExplicitCusps.points65
#print axioms BSDExplicitCusps.sum41
#print axioms BSDExplicitCusps.sum65
#print axioms BSDCuspTwist.birch
#print axioms BSDCuspTwist.gauss_nonzero
#print axioms BSDCuspTwist.twist_5_13
#print axioms BSDCuspTwist.central_eq_omega
#print axioms BSDCuspTwist.order_lower
#print axioms BSDCentralVanishing.omega41
#print axioms BSDCentralVanishing.omega65
#print axioms BSDCentralVanishing.central_vanishing
#print axioms BSDCongruentDescent.rank_bound_of_classes
#print axioms BSDRankTwoPoints.rank_ge_two
#print axioms BSDRankTwoPoints.rank_lower_41
#print axioms BSDRankTwoPoints.rank_lower_65
#print axioms BSDRankTwoDescent.rank_41
#print axioms BSDRankTwoDescent.rank_65
#print axioms BSDSecondMellin.second
#print axioms BSDSecondMellin.weakBSD_of_moment
#print axioms BSDSecondCertificate.check41
#print axioms BSDSecondCertificate.check65
#print axioms BSDSecondCertificate.sum_loss_le
#print axioms BSDSecondCertificate.negative_moment_bound
#print axioms BSDSecondIntegral.log_sq_le
#print axioms BSDSecondIntegral.upper
#print axioms BSDSecondIntegral.lower
#print axioms BSDSecondIntegral.series
#print axioms BSDRankTwoModels.moment_positive
#print axioms BSDRankTwoModels.weakBSD_C41
#print axioms BSDRankTwoModels.weakBSD_C65
#print axioms BSDRankTwoModels.rank_and_order
#print axioms BSDRankTwoModels.partners
#print axioms BSDMellinVariation.Kernel.entire
#print axioms BSDMellinVariation.Kernel.derivatives
#print axioms BSDMellinVariation.Kernel.integrable_weight
#print axioms BSDMellinVariation.Kernel.central_derivative
#print axioms BSDMellinVariation.Kernel.chart_integral
#print axioms BSDMellinVariation.Kernel.order_le_of_chart
#print axioms BSDMellinVariation.Kernel.order_le_of_cuts
#print axioms BSDMellinVariation.Kernel.both_signs_of_order_gt
#print axioms BSDMellinVariation.Kernel.real_derivative_sum_pos
#print axioms BSDMellinVariation.Kernel.logWeighted_sign
#print axioms BSDMellinVariation.Kernel.logWeighted_derivative
#print axioms BSDMellinVariation.Kernel.logWeighted_order
#print axioms BSDCongruentVariation.completed_zero
#print axioms BSDCongruentVariation.logWeighted_at_one
#print axioms BSDCongruentVariation.both_signs
#print axioms BSDRealZeros.weighted_rolle
#print axioms BSDRealZeros.no_five_real_zeros
#print axioms BSDPrimePairBinary.binary_classes
#print axioms BSDPrimePairBinary.axis_counts
#print axioms BSDPrimePairBinary.no_squares
#print axioms BSDPrimePairTernary.counts
#print axioms BSDPrimePairTernary.signed_count
#print axioms BSDPrimePairTernary.unequal
#print axioms BSDPeriodMatrices.exists_word
#print axioms BSDPeriodMatrices.factor_symmetric
#print axioms BSDCuspAction.at_matrix
#print axioms BSDCuspAction.adj_action
#print axioms BSDPeriodResidues.regular_phase
#print axioms BSDPeriodResidues.fixed
#print axioms BSDReflectedCusps.good
#print axioms BSDReflectedCusps.same_inverse
#print axioms BSDReflectedCusps.fixed_inverse
#print axioms BSDPrimeQuadrants.paired_sum
#print axioms BSDSemiprimeCuspSum.quadrant
#print axioms BSDHeckeCusps.distribution
#print axioms BSDCharacterQuadrants.correction
#print axioms BSDSemiprimeCharacters.signed
#print axioms BSDDoubleBirch.birch_pair
#print axioms BSDSemiprimeCentral.central
#print axioms BSDSemiprimeCentral.order_zero
#print axioms BSDSemiprimeDual.dual
#print axioms BSDSemiprimeRank.rank_zero
#print axioms BSDSemiprimeModels.weakBSD
#print axioms BSDSemiprimeModels.four_models
#print axioms BSDSemiprimeModels.infinite_multiples
#print axioms BSDEighthTranslate.translate
#print axioms BSDCuspEvaluator.pair_correct
#print axioms BSDCuspEvaluator.correct
#print axioms BSDIteratedBirch.weight_eq
#print axioms BSDIteratedBirch.birch_list
#print axioms BSDEvenTwistMellin.central
#print axioms BSDEvenTwistMellin.continuation
#print axioms BSDCentralValueAlgorithm.radial
#print axioms BSDCentralValueAlgorithm.odd_identity
#print axioms BSDCentralValueAlgorithm.even_identity
#print axioms BSDCentralValueAlgorithm.correct_order
#print axioms BSDCentralValueAlgorithm.weakBSD_of_rank_zero
#print axioms BSDCentralReductionCertificate.analytic
#print axioms BSDEvenSemiprimeChecks.of_primes
#print axioms BSDEvenSemiprimeChecks.at114
#print axioms BSDEvenSemiprimeChecks.at130
#print axioms BSDEvenSemiprimeChecks.at418
#print axioms BSDQuarticInfinite8.infinite_of_quartic
#print axioms BSDTriangleRankZero.no_triangle
#print axioms BSDTriangleRankZero.no_triangle_even_pair
#print axioms BSDCentralReductionCertificate.arithmetic_iff
#print axioms BSDTriangleSymbol.squarefreePart_mul_square
#print axioms BSDTriangleSymbol.arithmetic_iff_pairs
#print axioms BSDTriangleSymbol.arithmetic_iff_test
#print axioms BSDTriangleSymbol.test_iff_rank_zero_weakBSD
#print axioms BSDTriangleSymbol.test_small
#print axioms BSDPeriodResidues.translated
#print axioms BSDJacobiPeriods.merge
#print axioms BSDJacobiPeriods.twistSign_sq
#print axioms BSDJacobiPeriods.flatten
#print axioms BSDJacobiPeriods.sumAt_eq_zero_iff
#print axioms BSDJacobiPeriods.agrees
#print axioms BSDJacobiPeriods.reflect
#print axioms BSDJacobiPeriods.odd_components
#print axioms BSDJacobiPeriods.even_components
#print axioms BSDJacobiPeriods.integer_criterion
#print axioms BSDJacobiPeriods.half_real
#print axioms BSDJacobiPeriods.half_imaginary
#print axioms BSDJacobiPeriods.half_diagonal
#print axioms BSDJacobiPeriods.half_eq
#print axioms BSDJacobiPeriods.arithmetic_iff_half
#print axioms BSDJacobiPeriods.examples
#print axioms BSDJacobiPeriods.summands34
#print axioms BSDEighthReciprocity.inverse
#print axioms BSDEighthReciprocity.swaps
#print axioms BSDEighthReciprocity.real_mod_four
#print axioms BSDEighthReciprocity.real_mod_four_five
#print axioms BSDEighthReciprocity.signed_swap
#print axioms BSDSplitHecke.hecke
#print axioms BSDSplitHecke.distribution
#print axioms BSDEvenPrimeFamily.nonvanishing
#print axioms BSDEvenPrimeFamily.rank_order
#print axioms BSDEvenPrimeFamily.weakBSD
#print axioms BSDEvenPrimeFamily.four_models
#print axioms BSDEvenPrimeFamily.infinite_parameters
#print axioms BSDFivePairQuadrant.partner_invol
#print axioms BSDFivePairQuadrant.partner_free
#print axioms BSDFivePairQuadrant.quadrant
#print axioms BSDFivePairHecke.mass_cell
#print axioms BSDFivePairHecke.row
#print axioms BSDFivePairHecke.marginal
#print axioms BSDFivePairFamily.signed_pair
#print axioms BSDFivePairFamily.nonvanishing
#print axioms BSDFivePairFamily.rank_order
#print axioms BSDFivePairFamily.weakBSD
#print axioms BSDFivePairFamily.four_models
#print axioms BSDFivePairFamily.infinite_multiples
#print axioms BSDFivePairQuadrant.mixed_quadrant
#print axioms BSDFivePairHecke.marginal_general
#print axioms BSDFivePairFamily.certificate_eq
#print axioms BSDMixedPairFamily.single_sum
#print axioms BSDMixedPairFamily.residue
#print axioms BSDMixedPairFamily.rank_order
#print axioms BSDMixedPairFamily.weakBSD
#print axioms BSDMixedPairFamily.four_models
#print axioms BSDMixedPairFamily.infinite_partners
#print axioms BSDPeriodResidues.ordinary_imag
#print axioms BSDOddPairQuadrant.im_recip
#print axioms BSDOddPairQuadrant.im_mod_four
#print axioms BSDOddPairQuadrant.free_quadrant
#print axioms BSDOddPairHecke.marginal
#print axioms BSDOddPairHecke.single_three
#print axioms BSDOddPairFamily.certificate_eq
#print axioms BSDOddPairFamily.residue
#print axioms BSDOddPairFamily.rank_order
#print axioms BSDOddPairFamily.triangle_mod_thirty_two
#print axioms BSDOddPairFamily.weakBSD
#print axioms BSDOddPairFamily.four_models
#print axioms BSDOddPairFamily.infinite_partners
#print axioms BSDPeriodResidues.ordinary_coords
#print axioms BSDEighthReciprocity.translated_coords
#print axioms BSDTwistDivisibility.iter_dvd_family
#print axioms BSDTwistDivisibility.iter_dvd
#print axioms BSDCertificateDivisibility.sum_dvd
#print axioms BSDCertificateDivisibility.certificate_dvd
#print axioms BSDCertificateDivisibility.triangle_divisibility
#print axioms BSDImaginaryDivisibility.ordinary_period
#print axioms BSDImaginaryDivisibility.imaginary_dvd
#print axioms BSDNormalizedTwists.sum_dvd
#print axioms BSDNormalizedTwists.certificate_dvd
#print axioms BSDNormalizedTwists.recover_certificate
#print axioms BSDNormalizedTwists.arithmetic_iff_normalized
#print axioms BSDCentralMagnitude.prime_gauss
#print axioms BSDCentralMagnitude.factor_norm
#print axioms BSDCentralMagnitude.odd_magnitude
#print axioms BSDCentralMagnitude.even_magnitude
#print axioms BSDCentralMagnitude.odd_gap
#print axioms BSDCentralMagnitude.even_gap
#print axioms BSDCentralMagnitude.withinGap_iff
#print axioms BSDCentralMagnitude.arithmetic_iff_gap
#print axioms BSDTunnellEuler.hasProd
#print axioms BSDTunnellEuler.even_triangle_of_coates
#print axioms BSDTunnellPeriods.base_rational
#print axioms BSDTunnellPeriods.odd_central_rational
#print axioms BSDOddCharacter.norm_nonresidue
#print axioms BSDTunnellWeights.weight_sum_zero
LEAN
run_lean "$build/BSDSamplingAxioms.lean"

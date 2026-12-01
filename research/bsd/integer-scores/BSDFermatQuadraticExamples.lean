import BSDFermat457Arithmetic
import BSDFermatQuadraticPrefixes
import BSDFermatQuadraticCriterion
import BSDFermatSplineControl

/-! Quantitative second-moment bounds at 109 and 457 and weak BSD at 457. -/
namespace BSDFermatQuadraticExamples
open BSDFermatQuadraticCriterion BSDFermatQuadraticPrefixes BSDFermatTwistTheta
open BSDFermatSecondOrderTest BSDFermatTwistParity BSDFermatCoefficientTable

private theorem certified {d B N L : ℕ} (prime : Nat.Prime d) (hn : 0<N)
    (box : 4*N<3*(B+1)^2) (hc : cert d B N L) {l u : ℚ} (hp : 0<l)
    (lo : (l:ℝ) ≤ scale d) (hi : scale d ≤ (u:ℝ)) (hu : u≤1) :
    (margin l u N L:ℝ) ≤ second d :=
  lower (P:=1048576) (by decide) hn (twisted d (base B))
    (fun j hj ↦ correct prime B _ (by omega)) hc.1 hc.2 hp lo hi hu

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem lower_109 : 41 < second 109 := by
  obtain ⟨lo,hi⟩ := BSDFermatTwoMoments.scale_interval 109 (1/109) (2/109)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := certified (by norm_num) (by decide) (by decide) twist109 (by norm_num) lo hi (by norm_num)
  exact lt_of_lt_of_le (by exact_mod_cast (by decide +kernel : (41:ℚ) < margin (1/109) (2/109) 1307 8)) h

theorem separates_109 : 41 < second 109 ∧
    (BSDLogSplineCertificate.run 1048576 (BSDLogSplineMoment.adjusted (c 109)) 1307).valid=false :=
  ⟨lower_109,BSDFermatSplineControl.fails_109 (by decide)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem lower_457 : 68 < second 457 := by
  obtain ⟨lo,hi⟩ := BSDFermatTwoMoments.scale_interval 457 (6/(5*457)) (5/(4*457))
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := certified (by norm_num) (by decide) (by decide) twist457 (by norm_num) lo hi (by norm_num)
  exact lt_of_lt_of_le (by exact_mod_cast (by decide +kernel : (68:ℚ) < margin (6/(5*457)) (5/(4*457)) 2100 2)) h

theorem weakBSD_457 : WeierstrassCurve.Affine.NumberField.WeakBSD (E 457) := by
  have p : Nat.Prime 457 := by norm_num
  apply (weakBSD_rank_two_iff (D:=457) (by decide) p.squarefree
    (BSDMordellPrior.OMAF36.leadF2_prime_factors p (by decide)) (by decide) BSDFermat457Arithmetic.rank_two).mpr
  exact ⟨BSDFermat457Arithmetic.central,(lt_trans (by norm_num) lower_457).ne'⟩

theorem partner_457 : BSDMordellCompanions.AtRank (-41231804976) 2 := by
  have w := weakBSD_457
  have r := BSDFermat457Arithmetic.rank_two
  have eq : E 457=(BSDMordellScaling.curve (1527103888:ℚ)).toAffine := by norm_num [E]
  rw [eq] at w r
  convert BSDMordellCompanions.partner_atRank (b:=(1527103888:ℚ)) (by norm_num) w r using 1
  norm_num

end BSDFermatQuadraticExamples

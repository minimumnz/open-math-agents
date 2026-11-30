import BSDFermatCubicRank
import BSDFermatCubicTheta
import BSDFermatCubicCentral

/-! Weak BSD for the Fermat cubic and its rational three-isogenous partner. -/
namespace BSDFermatCubicBSD
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellCompanions
open BSDFermatCubicTheta BSDFermatCubicCentral

theorem central_nonzero : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    HasseWeil.HasMeromorphicContinuation (curve (16:ℚ)) L ∧ L 1 ≠ 0 ∧
    meromorphicOrderAt L 1 = 0 := by
  have := elliptic (b := (16:ℚ)) (by norm_num)
  have hj : (curve (16:ℚ)).j = 0 := by
    apply (curve (16:ℚ)).j_eq_zero_iff.mpr
    norm_num [curve, WeierstrassCurve.c₄, b₂, b₄]
  have hfe (t : ℝ) (ht : 0<t) :
      (∑' n : ℕ, ((curve (16:ℚ)).LFunction n : ℝ)*Real.exp (-scale*n/t)) =
      t^2* ∑' n : ℕ, ((curve (16:ℚ)).LFunction n : ℝ)*Real.exp (-scale*n*t) := by
    convert inversion t ht using 1
    · apply tsum_congr
      intro n
      unfold BSDFermatCubicCentral.scale
      congr 2
      ring
    · congr 1
      apply tsum_congr
      intro n
      unfold BSDFermatCubicCentral.scale
      congr 2
      ring
  obtain ⟨L, hLd, hLe, hL1⟩ := BSDMordellPrior.OMACM8.exists_entire_of_theta_fe_even
    (fun n : ℕ ↦ ((curve (16:ℚ)).LFunction n : ℝ)) scale scale_pos
    (BSDMordellPrior.OMACM8.real_bound BSDFermatCubicDual.bound) hfe positive
    (BSDMordellPrior.OMACM8.real_summable fun s hs ↦
      BSDMordellPrior.OMAJ0.leadE_lseriesSummable_of_j_eq_zero _ hj hs)
  refine ⟨L,hLd,⟨fun s ↦ (hLd.analyticAt s).meromorphicAt, fun s hs ↦ ?_⟩,hL1,?_⟩
  · rw [hLe s hs]
    rfl
  · rw [(hLd.analyticAt 1).meromorphicOrderAt_eq,
      (hLd.analyticAt 1).analyticOrderAt_eq_zero.mpr hL1]
    rfl

theorem atRank16 : AtRank 16 0 := by
  obtain ⟨L,_,hL,_,hord⟩ := central_nonzero
  have hr := BSDFermatCubicRank.rank_16
  refine ⟨hr, ⟨L,hL,by rw [hord,hr]; rfl⟩, fun F hF ↦ ?_⟩
  exact (meromorphicOrderAt_congr (hF.unique hL 1)).trans hord

theorem atRankNeg432 : AtRank (-432) 0 := by
  have h := partner_atRank (b := (16:ℚ)) (by norm_num) atRank16.2.1 atRank16.1
  rwa [show (-27*16:ℚ) = -432 by norm_num] at h

end BSDFermatCubicBSD

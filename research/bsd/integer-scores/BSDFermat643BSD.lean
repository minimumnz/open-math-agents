import BSDFermat643Prefix
import BSDLogSplineTail
import BSDFermatMinus643

/-! Weak Birch and Swinnerton-Dyer at rational rank two for the Fermat twist
by −643, from a certified signed prefix and a bound on the infinite tail. -/
namespace BSDFermat643BSD
open BSDFermatTwistParity BSDFermatTwistTheta BSDFermatSecondOrderTest BSDFermatMinus643

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem tail_check :
    let l : ℚ := 1/534
    let u : ℚ := 1/528
    3*(1/(1+l))^(3584+1)/(l^2*(3584+1:ℚ)*(1-1/(1+l))) < 9*(1-u)^21/(8*u) := by
  decide +kernel

theorem second_positive : 0 < second 643 := by
  obtain ⟨lo,hi⟩ := BSDFermatTwoMoments.scale_interval 643 (1/534) (1/528)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact BSDLogSplineTail.positive (a:=c 643) (fun n ↦ by exact_mod_cast bound 643 n)
    (by norm_num) lo hi (by norm_num) 3584
    (BSDFermat643Prefix.lower (lt_of_lt_of_le (by norm_num) lo)) tail_check

theorem weakBSD : WeierstrassCurve.Affine.NumberField.WeakBSD (E (-643)) :=
  weakBSD_iff_second.mpr second_positive.ne'

theorem rank_and_order :
    Module.finrank ℤ (E (-643)).Point=2 ∧
    ∀ {L : ℂ → ℂ}, HasseWeil.HasMeromorphicContinuation (E (-643)) L → meromorphicOrderAt L 1=2 := by
  refine ⟨rank_two,?_⟩
  intro L hL
  obtain ⟨F,hF,ord⟩ := weakBSD
  rw [meromorphicOrderAt_congr (hL.unique hF 1),ord,rank_two]
  rfl

/-- The rational three-isogeny gives weak BSD and exact rank two on the companion curve. -/
theorem partner : BSDMordellCompanions.AtRank 114846209424 2 := by
  have he : E (-643)=(BSDMordellScaling.curve (-4253563312:ℚ)).toAffine := by norm_num [E]
  have w := weakBSD
  have r := rank_two
  rw [he] at w r
  convert BSDMordellCompanions.partner_atRank (b:=(-4253563312:ℚ)) (by norm_num) w r using 1
  norm_num

end BSDFermat643BSD

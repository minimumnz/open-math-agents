import BSDMordellCompanions

/-! An exact central order computation for the positive prime twist at 877. -/
namespace BSDMordellOrder877
open WeierstrassCurve.Affine BSDMordellPrior BSDMordellScaling
open BSDMordellPrior.OMAR2J
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem central_zero : OMABL.leadB3_S36 877=0 :=
  (OMABL.leadB3_S36_eq_zero_iff (p:=877) (by norm_num) (by norm_num) (by decide)).mpr (by decide +kernel)

theorem order_two : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    HasseWeil.HasMeromorphicContinuation (curve (877^3:ℚ)) L ∧ meromorphicOrderAt L 1=2 := by
  have h := leadO3_cube_twist_order_two (p:=877) (by norm_num) (by norm_num) (by decide) central_zero
    (leadO4_cube_twist_crit (p:=877) (by norm_num) (by decide) 2113 (by decide) (by decide)
      (12485083 / 12500000) (19976133 / 20000000) (by norm_num) (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel : leadO4_stages (leadO4_tabTw 877) (12485083 / 12500000) (19976133 / 20000000) 300 7 ∧ _).2)
  convert h using 1 <;> norm_num [curve]

end BSDMordellOrder877

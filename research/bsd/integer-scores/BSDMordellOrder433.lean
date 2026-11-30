import BSDMordellCompanions

/-! An exact central order computation for the negative prime twist at 433. -/
namespace BSDMordellOrder433
open WeierstrassCurve.Affine BSDMordellPrior BSDMordellScaling
open BSDMordellPrior.OMAR2J
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem central_zero : OMABL.leadB3_S144 433=0 :=
  (OMABL.leadB3_S144_eq_zero_iff (p:=433) (by norm_num) (by norm_num) (by decide)).mpr (by decide +kernel)

theorem order_two : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    HasseWeil.HasMeromorphicContinuation (curve (-433^3:ℚ)) L ∧ meromorphicOrderAt L 1=2 := by
  have h := leadO3_neg_cube_twist_order_two (p:=433) (by norm_num) (by norm_num) (by decide) central_zero
    (leadO4_neg_cube_twist_crit (p:=433) (by norm_num) (by decide) 2113 (by decide) (by decide)
      (99879149 / 100000000) (1997583 / 2000000) (by norm_num) (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel : leadO4_stages (leadO4_tabTwd 433) (99879149 / 100000000) (1997583 / 2000000) 300 7 ∧ _).2)
  convert h using 1 <;> norm_num [curve]

end BSDMordellOrder433

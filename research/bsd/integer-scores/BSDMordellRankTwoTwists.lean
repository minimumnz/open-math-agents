import BSDMordellRank433
import BSDMordellOrder433
import BSDMordellRank877
import BSDMordellOrder877

/-! Weak BSD at rank two for the signed prime twists −433 and +877,
and for their partners under the rational three-isogeny. -/
namespace BSDMordellRankTwoTwists
open WeierstrassCurve.Affine BSDMordellScaling BSDMordellCompanions

private theorem combine {b : ℚ} (hr : Module.finrank ℤ (curve b).toAffine.Point=2)
    (ha : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ HasseWeil.HasMeromorphicContinuation (curve b) L ∧ meromorphicOrderAt L 1=2) :
    AtRank b 2 := by
  obtain ⟨L,_,hL,ho⟩ := ha
  refine ⟨hr,⟨L,hL,by rw [hr,ho]; rfl⟩,?_⟩
  intro F hF
  exact (meromorphicOrderAt_congr (hF.unique hL 1)).trans ho

theorem negative433 : AtRank (-433^3) 2 := combine BSDMordellRank433.rank_two BSDMordellOrder433.order_two
theorem positive877 : AtRank (877^3) 2 := combine BSDMordellRank877.rank_two BSDMordellOrder877.order_two

theorem partner433 : AtRank (1299^3) 2 := by
  convert partner_atRank (b:=(-433^3:ℚ)) (by norm_num) negative433.2.1 negative433.1 using 1 <;> norm_num
theorem partner877 : AtRank ((-2631)^3) 2 := by
  convert partner_atRank (b:=(877^3:ℚ)) (by norm_num) positive877.2.1 positive877.1 using 1 <;> norm_num

end BSDMordellRankTwoTwists

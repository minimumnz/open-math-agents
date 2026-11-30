import BSDMordellRankWitness
import BSDMordellCompanions

/-! The negative prime twist at 433 has rational rank two. -/
namespace BSDMordellRank433
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellRankWitness BSDMordellPrior

theorem rank_two : Module.finrank ℤ (curve (-433^3:ℚ)).toAffine.Point=2 := by
  let b : ℤ := -(433^3)*36^6
  have h0 : (-433^3:ℚ)≠0 := by norm_num
  have hc : (b:ℚ)=36^6*(-433^3) := by norm_num [b]
  have := elliptic h0
  have := elliptic (b:=(b:ℚ)) (by norm_num [b])
  let e := scale (u:=(36:ℚ)) (by norm_num) hc
  have hr : 2≤Module.finrank ℤ (curve (b:ℚ)).toAffine.Point := by
    apply integral_rank_two (b:=b) (x:=59321*9^2) (y:=14436653*9^3)
      (X:=2224321) (Y:=3971954465) (p:=5) (q:=7)
    · norm_num [b]
    · norm_num [b]
    · norm_num [b]
    · norm_num [b]
    · decide
    · decide
  refine le_antisymm ?_ (hr.trans_eq e.toIntLinearEquiv.finrank_eq.symm)
  exact OMAIS.leadI_finrank_cube_le_two_neg (p:=433) (by norm_num) (by decide)

end BSDMordellRank433

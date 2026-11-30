import BSDMordellRankWitness
import BSDMordellCompanions

/-! The positive prime twist at 877 has rational rank two. -/
namespace BSDMordellRank877
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellRankWitness BSDMordellPrior

theorem rank_two : Module.finrank ℤ (curve (877^3:ℚ)).toAffine.Point=2 := by
  let b : ℤ := (877^3)*5^6
  have h0 : (877^3:ℚ)≠0 := by norm_num
  have hc : (b:ℚ)=5^6*(877^3) := by norm_num [b]
  have := elliptic h0
  have := elliptic (b:=(b:ℚ)) (by norm_num [b])
  let e := scale (u:=(5:ℚ)) (by norm_num) hc
  have hr : 2≤Module.finrank ℤ (curve (b:ℚ)).toAffine.Point := by
    apply integral_rank_two (b:=b) (x:=851*5^2) (y:=35928*5^3)
      (X:=89454) (Y:=20766483) (p:=7) (q:=7)
    · norm_num [b]
    · norm_num [b]
    · norm_num [b]
    · norm_num [b]
    · decide
    · decide
  refine le_antisymm ?_ (hr.trans_eq e.toIntLinearEquiv.finrank_eq.symm)
  exact OMAIS.leadI_finrank_cube_le_two_pos (p:=877) (by norm_num) (by decide)

end BSDMordellRank877

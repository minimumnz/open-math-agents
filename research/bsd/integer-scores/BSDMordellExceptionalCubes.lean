import BSDMordellCompanions
import BSDMordellTripling

/-! The two exceptional entries of the small-prime tables follow from
explicit cubic descent conditions. The analytic inputs are the checked
central nonvanishing results in the pinned Mordell-curve library. -/
namespace BSDMordellExceptionalCubes
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling
open BSDMordellCubicLift BSDMordellTripling BSDMordellPrior

theorem positive_61 (h : CubeCondition 226981) (h' : CubeCondition (-27*226981)) :
    NumberField.WeakBSD (curve (226981:ℚ)) :=
  OMABL.leadB4_weakBSD_cube_61_of_rank (rank_zero_of_cube_conditions (by norm_num) h h')

theorem negative_37 (h : CubeCondition (-50653)) (h' : CubeCondition (-27*(-50653))) :
    NumberField.WeakBSD (curve (-50653:ℚ)) :=
  OMABL.leadB4_weakBSD_cube_neg_37_of_rank (rank_zero_of_cube_conditions (by norm_num) h h')

end BSDMordellExceptionalCubes

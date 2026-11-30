import BSDMordellReal61
import BSDMordellImag183
import BSDMordellCompanions

/-! Rank and central order zero for the positive prime twist at 61 and its
three-isogenous partner. The positive prime tables are complete through 113. -/
namespace BSDMordellPositive61
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellCubicLift
open BSDMordellCompanions BSDMordellPrior

theorem algebraic_rank : Module.finrank ℤ (curve (226981:ℚ)).toAffine.Point=0 := by
  apply BSDMordellTripling.rank_zero_of_cube_conditions (by decide)
  · convert BSDMordellReal61.cube using 1 <;> norm_num
  · convert BSDMordellImag183.cube using 1 <;> norm_num

theorem ranks : AtRank (226981) 0 := by
  have h := OMABL.leadB4_weakBSD_cube_61_of_rank algebraic_rank
  refine ⟨algebraic_rank,h,?_⟩
  obtain ⟨L,hL,ho⟩ := h
  intro F hF
  rw [meromorphicOrderAt_congr (hF.unique hL 1),ho]
  have hr : Module.finrank ℤ (Point (⟨0,0,0,0,226981⟩ : Affine ℚ))=0 := algebraic_rank
  rw [hr]

theorem partner_ranks : AtRank ((-183)^3) 0 := by
  convert partner_atRank (b:=(226981:ℚ)) (by decide) ranks.2.1 algebraic_rank using 1 <;> norm_num

theorem prime_table (p : ℕ) (hp : p.Prime) (h5 : 5≤p) (hle : p≤113) :
    NumberField.WeakBSD (curve ((p:ℚ)^3)) ∧ NumberField.WeakBSD (curve (-27*(p:ℚ)^3)) := by
  by_cases he : p=61
  · subst p
    constructor
    · convert ranks.2.1 using 1 <;> norm_num
    · convert partner_ranks.2.1 using 1 <;> norm_num
  · exact ⟨by simpa [curve] using OMAJ0T.weakBSD_cube_prime_le_113 p hp h5 hle he,
      (prime_tables p hp h5).1 hle he⟩

end BSDMordellPositive61

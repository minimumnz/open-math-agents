import BSDMordellPell111
import BSDMordellRealClass

/-! Rank and central order zero on y²=x³−37³ and its three-isogenous
partner. This completes the negative small-prime table through 157. -/
namespace BSDMordellNegative37
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellCubicLift
open BSDMordellOrdinaryDescent BSDMordellCompanions BSDMordellPrior
open QuadraticNumberFields

theorem positive111_cube : CubeCondition ((111:ℚ)^3) := by
  intro x y hp
  obtain ⟨t,u,v,ht,hy,he⟩ := integral_unit_cube 111 (by decide) BSDMordellRealClass.classNumber_coprime
    (by decide) hp
  obtain ⟨s,hs|hs|hs⟩ := BSDMordellPell111.unit_product u v
  · exact of_integral_cube (d:=111) (by decide) ht hy s (he.trans hs)
  · exact ((BSDMordellPell111.off_unit ht s).1 (he.trans hs)).elim
  · exact ((BSDMordellPell111.off_unit ht s).2 (he.trans hs)).elim

theorem algebraic_rank : Module.finrank ℤ (curve (-50653:ℚ)).toAffine.Point=0 := by
  apply BSDMordellTripling.rank_zero_of_cube_conditions (by decide)
  · convert neg37_cube using 1 <;> norm_num
  · convert positive111_cube using 1 <;> norm_num

theorem ranks : AtRank (-50653) 0 := by
  have h := OMABL.leadB4_weakBSD_cube_neg_37_of_rank algebraic_rank
  refine ⟨algebraic_rank,h,?_⟩
  obtain ⟨L,hL,ho⟩ := h
  intro F hF
  rw [meromorphicOrderAt_congr (hF.unique hL 1),ho]
  have hr : Module.finrank ℤ (Point (⟨0,0,0,0,-50653⟩ : Affine ℚ))=0 := algebraic_rank
  rw [hr]

theorem partner_ranks : AtRank (111^3) 0 := by
  convert partner_atRank (b:=(-50653:ℚ)) (by decide) ranks.2.1 algebraic_rank using 1 <;> norm_num

theorem prime_table (p : ℕ) (hp : p.Prime) (h5 : 5≤p) (hle : p≤157) :
    NumberField.WeakBSD (curve (-(p:ℚ)^3)) ∧ NumberField.WeakBSD (curve (27*(p:ℚ)^3)) := by
  by_cases he : p=37
  · subst p
    rw [show -((37:ℕ):ℚ)^3= -50653 by norm_num,show 27*((37:ℕ):ℚ)^3=111^3 by norm_num]
    exact ⟨ranks.2.1,partner_ranks.2.1⟩
  · exact ⟨by simpa [curve] using OMAJ0T.weakBSD_cube_neg_prime_le_157 p hp h5 hle he,
      (prime_tables p hp h5).2 hle he⟩

end BSDMordellNegative37

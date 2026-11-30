import BSDMordellThreeIsogeny
import Mathlib.NumberTheory.FLT.Three

/-! Rational points on the Mordell model of the Fermat cubic. -/
namespace BSDFermatCubicRank
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open BSDMordellScaling

/-- The affine rational points on this model are precisely (12, 36) and (12, −36). -/
theorem affine_points (x y : ℚ) :
    (curve (-432 : ℚ)).toAffine.Equation x y ↔ x = 12 ∧ (y = 36 ∨ y = -36) := by
  rw [equation]
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      norm_num at h
      nlinarith [sq_nonneg y]
    have hc : (36 + y)^3 + (36 - y)^3 = (6*x)^3 := by
      linear_combination 216 * h
    have hy : y = 36 ∨ y = -36 := by
      by_contra! hn
      exact fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree
        (36+y) (36-y) (6*x) (by intro hz; apply hn.2; linarith)
        (sub_ne_zero.mpr (Ne.symm hn.1)) (mul_ne_zero (by norm_num) hx) hc
    refine ⟨(show Odd 3 by decide).pow_injective ?_, hy⟩
    rcases hy with rfl | rfl <;> norm_num at h ⊢ <;> linarith
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num

theorem finite_points : Finite (curve (-432 : ℚ)).toAffine.Point := by
  have hs : (Set.univ : Set (curve (-432 : ℚ)).toAffine.Point).Finite := by
    apply ((finite_preimage_xRep0 (W := (curve (-432 : ℚ)).toAffine) 12).union
      (Set.finite_singleton 0)).subset
    intro P _
    cases P with
    | zero => exact Or.inr rfl
    | some x y h => exact Or.inl ((affine_points x y).mp h.1).1
  exact Set.finite_univ_iff.mp hs

theorem rank_neg432 : Module.finrank ℤ (curve (-432 : ℚ)).toAffine.Point = 0 := by
  have := finite_points
  exact OMACM8.cm8Rn1_finrank_int_of_finite _

theorem rank_16 : Module.finrank ℤ (curve (16 : ℚ)).toAffine.Point = 0 := by
  rw [BSDMordellThreeIsogeny.rank_eq 16 (by norm_num)]
  rw [show (-27 * 16 : ℚ) = -432 by norm_num]
  exact rank_neg432

end BSDFermatCubicRank

import BSDShortDescentBound
import BSDPrimitiveModels

/-! The integral cubic descent bound in the original rational Weierstrass model. -/
namespace BSDRationalCubicDescent
open WeierstrassCurve WeierstrassCurve.Affine BSDPrimitiveModels BSDRankZeroIsogenyClass
open BSDShortCubicField BSDShortCubicIntegers BSDShortDescentBound BSDIdealSquareSupport
noncomputable section

private theorem irreducible_of_no_two (a b : ℤ) [(short a b).IsElliptic]
    (noTwo : ∀ P : (short a b).Point, 2 • P=0 → P=0) : Irreducible (f a b) := by
  apply BSDShortCubicField.irreducible
  intro x hx
  have hp : (short a b).Nonsingular x 0 := equation_iff_nonsingular.mp
    (BSDShortTwoDivision.equation.mpr (by simpa using hx.symm))
  let P : (short a b).Point := .some x 0 hp
  have neg : -P=P := by
    change -Point.some x 0 hp=Point.some x 0 hp
    rw [Point.neg_some,Point.some.injEq]; simp [Affine.negY,short]
  have zero := noTwo P (by rw [two_nsmul,←neg_eq_iff_add_eq_zero]; exact neg)
  change Point.some x 0 hp=Point.zero at zero
  cases zero

private def changeEquiv (E : Affine ℚ) [E.IsElliptic] (D : VariableChange ℚ)
    (W : Affine ℚ) (h : D • E=W) : W.Point ≃+ E.Point := by
  subst W; exact Point.equivVariableChange E D

theorem rank_bound (E : Affine ℚ) [E.IsElliptic]
    (noTwo : ∀ P : E.Point, 2 • P=0 → P=0) :
    ∃ (D : VariableChange ℚ) (a b : ℤ), Primitive a b ∧ D • E=short a b ∧
      ∃ irr : Fact (Irreducible (f a b)), letI := irr
        2^Module.finrank ℤ E.Point ≤ 2^(exceptional a b).card*
          (Nat.card (TwoClasses (R a b))*2^NumberField.Units.rank (F a b)) := by
  obtain ⟨D,a,b,pr,eq⟩ := exists_primitiveShort E
  change D • E=short a b at eq
  let : (short a b).IsElliptic := eq ▸ (inferInstance : (D • E).IsElliptic)
  let e := changeEquiv E D (short a b) eq
  let irr : Fact (Irreducible (f a b)) := ⟨irreducible_of_no_two a b (by
    intro P hp
    apply e.injective
    rw [map_zero]
    exact noTwo (e P) (by rw [←map_nsmul,hp,map_zero]))⟩
  refine ⟨D,a,b,pr,eq,irr,?_⟩
  exact e.toIntLinearEquiv.finrank_eq ▸ BSDShortDescentBound.rank_bound a b

end
end BSDRationalCubicDescent

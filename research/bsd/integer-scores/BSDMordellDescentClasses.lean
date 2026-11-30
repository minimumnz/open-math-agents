import BSDMordellCubicIdeals
import FormClassGroup.ClassGroup.ClassNumber
import QuadraticNumberFields.Units.Imaginary

/-! Ideal class numbers used by the three-descent on the exceptional Mordell curves. -/
namespace BSDMordellDescentClasses
open QuadraticNumberFields

instance neg37_sf : Fact (Squarefree (-37:ℤ)) :=
  ⟨Int.squarefree_natAbs.mp (show Squarefree ((-37:ℤ).natAbs) from (by norm_num : Nat.Prime 37).squarefree)⟩
instance neg183_sf : Fact (Squarefree (-183:ℤ)) := by
  constructor
  apply Int.squarefree_natAbs.mp
  change Squarefree (3*61:ℕ)
  exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree,(by norm_num : Nat.Prime 61).squarefree⟩
instance neg37_one : Fact ((-37:ℤ)≠1) := ⟨by decide⟩
instance neg183_one : Fact ((-183:ℤ)≠1) := ⟨by decide⟩

theorem classNumber_neg37 : NumberField.classNumber (Qsqrtd ((-37:ℤ):ℚ))=2 := by
  rw [classNumber_qsqrtd_eq_reducedForms_card _ (by decide),
    BinaryQuadraticForm.enumPrimitiveReducedForms_card_eq_length]
  decide +kernel

theorem classNumber_neg183 : NumberField.classNumber (Qsqrtd ((-183:ℤ):ℚ))=8 := by
  rw [classNumber_qsqrtd_eq_reducedForms_card _ (by decide),
    BinaryQuadraticForm.enumPrimitiveReducedForms_card_eq_length]
  decide +kernel

end BSDMordellDescentClasses

import Rays
import Bounds
namespace ThreeFree
open OMA.S_oeis_a370526

def realPair (x y : ℕ) : ℝ × ℝ := (x,y)
noncomputable def matrixWord : List Letter → (ℝ × ℝ) → (ℝ × ℝ)
  | [], v => v
  | l::w, v => matrixWord w (if l.1 then delayed l.2 v else direct l.2 v)

theorem block_cast {l : Letter} {w : List Letter} {x y : ℕ} (H : follows (l::w) x y) :
    realPair (first l.1 x y) (remove3 (numerator l.1 x y)) =
      (if l.1 then delayed l.2 (realPair x y) else direct l.2 (realPair x y)) := by
  let z := numerator l.1 x y
  have eq : padicValNat 3 z = cost l := H.2.2.1
  have dv : 3^cost l ∣ z := eq ▸ pow_padicValNat_dvd
  have fac : 3^cost l*remove3 z=z := by
    rw [remove3,eq]; exact Nat.mul_div_cancel' dv
  have cast : (3:ℝ)^cost l*(remove3 z:ℝ)=z := by exact_mod_cast fac
  have inv : (remove3 z:ℝ)=weight l.2*(z:ℝ) := by
    unfold weight
    rw [one_div,inv_pow,← cast]
    change _ = ((3:ℝ)^cost l)⁻¹ * _
    field_simp
  change ((first l.1 x y : ℝ),(remove3 z:ℝ)) = _
  rw [inv]
  cases h : l.1 <;> simp [h,z,direct,delayed,first,numerator,realPair]

theorem word_cast (w : List Letter) {x y : ℕ} (hw : follows w x y) :
    matrixWord w (realPair x y) = realPair (b x y (lengthSteps w)) (b x y (lengthSteps w+1)) := by
  have transfer (w : List Letter) {x y : ℕ} (hw : follows w x y) :
      matrixWord w (realPair x y) = realPair (endpoint w x y).1 (endpoint w x y).2 := by
    induction w generalizing x y with
    | nil => rfl
    | cons l w ih => rw [matrixWord,← block_cast hw]; exact ih hw.2.2.2
  rw [transfer w hw,endpoint_eq w hw]

end ThreeFree

import IntervalDerivative

namespace FriendlyGaussian.Box
open Real

def aspectBox (b : ℚ) := (point ((1-b)/b)).rootBox

theorem aspectBox_sound {b : ℚ} (h : 0 ≤ (1-b)/b) : (aspectBox b).Holds (aspect b) := by
  unfold aspectBox aspect
  simpa only [Rat.cast_div,Rat.cast_sub,Rat.cast_one] using (holds_point ((1-b)/b)).rootBox h

def witnessDerivative (b z : ℚ) := derivativeBox (aspectBox b) (point z)

theorem witnessDerivative_sound {b z : ℚ} (hb : 0 ≤ (1-b)/b)
    (hz : z^2 ≤ 1) (hsize : ((1-b)/b)*z^2 ≤ 9) :
    (witnessDerivative b z).Holds (fz b z) := by
  have pos : 0 ≤ (1-(b:ℝ))/b := by exact_mod_cast hb
  have sq : (aspect b)^2 = (1-(b:ℝ))/b := Real.sq_sqrt pos
  apply derivativeBox_sound (aspectBox_sound hb) (holds_point z) (by exact_mod_cast hz)
  have H : ((1-(b:ℝ))/b)*(z:ℝ)^2 ≤ 9 := by exact_mod_cast hsize
  rw [←sq,←mul_pow] at H
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem first_derivative_left :
    let b : ℚ := 617/128000
    let z : ℚ := 2484195/10^7-379/8192
    (⟨-21631212819/10^15, -21631212816/10^15⟩ : Box).Holds (fz b z) := by
  dsimp only
  apply (witnessDerivative_sound (by decide +kernel) (by decide +kernel) (by decide +kernel)).widen <;>
    decide +kernel

theorem first_derivative_right :
    let b : ℚ := 999/1000
    let z : ℚ := 2484195/10^7-3689/8192
    (⟨-545558179922/10^12,-545558179920/10^12⟩ : Box).Holds (fz b z) := by
  dsimp only
  apply (witnessDerivative_sound (by decide +kernel) (by decide +kernel) (by decide +kernel)).widen <;>
    decide +kernel

#print axioms first_derivative_left
#print axioms first_derivative_right
end FriendlyGaussian.Box

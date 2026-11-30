import IntervalJoint

namespace FriendlyGaussian.Box

theorem first_probability_left :
    let b : ℚ := 617/128000
    let z : ℚ := 2484195/10^7-379/8192
    (⟨23387897178/10^17,23387897179/10^17⟩ : Box).Holds (overlap b z) := by
  dsimp only
  apply (witnessJoint_sound (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).widen <;> decide +kernel

theorem first_probability_right :
    let b : ℚ := 999/1000
    let z : ℚ := 2484195/10^7-3689/8192
    (⟨602714422242705/10^15,602714422242707/10^15⟩ : Box).Holds (overlap b z) := by
  dsimp only
  apply (witnessJoint_sound (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).widen <;> decide +kernel

#print axioms first_probability_left
#print axioms first_probability_right
end FriendlyGaussian.Box

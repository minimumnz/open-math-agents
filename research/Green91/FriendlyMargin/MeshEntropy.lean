import IntervalLogRange

namespace FriendlyGaussian.Box

def entropyBox (q : ℚ) : Box :=
  ((point (-q)).mul (logEndpoint q)).sub ((point (1-q)).mul (logEndpoint (1-q)))

theorem entropyBox_sound {q : ℚ}
    (l : 1 ≤ mantissa q) (u : mantissa q ≤ 2)
    (l' : 1 ≤ mantissa (1-q)) (u' : mantissa (1-q) ≤ 2) :
    (entropyBox q).Holds (-(q:ℝ) * Real.log q - (1-q) * Real.log (1-q)) := by
  unfold entropyBox
  simpa only [Rat.cast_neg,Rat.cast_sub,Rat.cast_one] using
    ((holds_point (-q)).mul (logEndpoint_sound l u)).sub
      ((holds_point (1-q)).mul (logEndpoint_sound l' u'))

/-- Upper endpoint of the leftmost leaf of the published mesh. -/
theorem first_entropy :
    let q : ℝ := 617/128000
    (⟨30524640864563/10^15,30524640864564/10^15⟩ : Box).Holds
      (-q*Real.log q-(1-q)*Real.log (1-q)) := by
  let r : ℚ := 617/128000
  have h := entropyBox_sound (q := r) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hx : (r:ℝ)=617/128000 := by norm_num [r]
  dsimp only
  rw [← hx]
  apply h.widen <;> decide +kernel

#print axioms first_entropy
end FriendlyGaussian.Box

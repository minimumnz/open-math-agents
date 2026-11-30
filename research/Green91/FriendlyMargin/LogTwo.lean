import IntervalLog

namespace FriendlyGaussian.Box

/-- Concrete replay of the normalizing constant in every logarithm. -/
theorem log_two_enclosure :
    (⟨6931471805599453094172321214581765680 / 10^37,
       6931471805599453094172321214581765681 / 10^37⟩ : Box).Holds (Real.log 2) := by
  have h : (point 2).Holds (2:ℝ) := by simpa using holds_point 2
  have log := normalizedLog_sound h (by decide) (by norm_num) (by norm_num)
  apply log.widen <;> decide +kernel

#print axioms log_two_enclosure
end FriendlyGaussian.Box

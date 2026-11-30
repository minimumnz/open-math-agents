import MeshLeafCheck
import MeshJoint

namespace FriendlyGaussian.Box
open Real

/-- Full tangent comparison for the first leaf of the outer partition. -/
theorem first_outer_leaf :
    let l : ℚ := 1/1000
    let u : ℚ := 617/128000
    let v : ℚ := -379/8192
    let w : ℚ := -3689/8192
    2*log 2+2*binEntropy (u:ℝ)+tangentBound gammaLo u l v+
      tangentBound gammaLo (1-(l:ℝ)) (1-(u:ℝ)) w < cutoff := by
  dsimp only
  apply check_leaf (l := 1/1000) (u := 617/128000) (v := -379/8192) (w := -3689/8192)
    (pl := ⟨23387897178/10^17,23387897179/10^17⟩)
    (dl := ⟨-21631212819/10^15,-21631212816/10^15⟩)
    (pr := ⟨602714422242705/10^15,602714422242707/10^15⟩)
    (dr := ⟨-545558179922/10^12,-545558179920/10^12⟩)
  · convert first_probability_left using 1 <;> norm_num [meshGamma]
  · convert first_derivative_left using 1 <;> norm_num [meshGamma]
  · convert first_probability_right using 1 <;> norm_num [meshGamma]
  · convert first_derivative_right using 1 <;> norm_num [meshGamma]
  all_goals decide +kernel

#print axioms first_outer_leaf
end FriendlyGaussian.Box

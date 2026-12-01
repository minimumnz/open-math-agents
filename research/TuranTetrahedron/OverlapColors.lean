import Mathlib

namespace CyclicLinkBound
/-- A color triple is forbidden exactly when it is monochromatic or has
a doubled color and a singleton of the preceding color. -/
def forbiddenColors (v a b j : Fin 3) : Bool :=
  -- j is the successor of the doubled color.
  [v,a,b].count (j-1) ≥ 2 && [v,a,b].count j == 0

theorem common_witness_color_count : ∀ v a b c d j l : Fin 3,
    forbiddenColors v a b j = true → forbiddenColors v c d l = true →
    [a,b].count l * [c,d].count j ≤ 2 := by decide +kernel
#print axioms common_witness_color_count
end CyclicLinkBound

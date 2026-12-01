import SevenBridge

/-! Exact extremal number on seven vertices. -/
namespace Tetrahedron
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem seven_upper (F : Finset (Finset V7)) (h : Valid univ F) : F.card ≤ 23 := by
  by_contra! large
  have incompatible := seven_implies_cover F h large
  rw [exhausted] at incompatible
  contradiction

def witness7 : Finset (Finset V7) := {{0,1,3}, {0,1,4}, {0,2,3}, {0,2,4}, {0,3,5}, {0,3,6}, {0,4,5}, {0,4,6}, {0,5,6}, {1,2,3}, {1,2,4}, {1,3,5}, {1,3,6}, {1,4,5}, {1,4,6}, {1,5,6}, {2,3,5}, {2,3,6}, {2,4,5}, {2,4,6}, {2,5,6}, {3,4,5}, {3,4,6}}
theorem sharp_seven : (∀ F : Finset (Finset V7), Valid univ F → F.card ≤ 23) ∧
    ∃ F : Finset (Finset V7), Valid univ F ∧ F.card = 23 :=
  ⟨seven_upper, witness7, by unfold Valid; decide, by decide⟩
#print axioms sharp_seven
end Tetrahedron

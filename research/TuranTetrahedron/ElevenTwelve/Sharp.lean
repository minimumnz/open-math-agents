import Nine

/-! Cyclic three-part witnesses for the sharp eight- and nine-vertex bounds. -/
namespace Tetrahedron
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cyclicFamily {n : ℕ} (part : Fin n → Fin 3) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard 3).filter fun t =>
    (∀ i : Fin 3, (t.filter (fun v => part v = i)).card = 1) ∨
    ∃ i : Fin 3, (t.filter (fun v => part v = i)).card = 2 ∧
      (t.filter (fun v => part v = i+1)).card = 1

def balancedFamily (n : ℕ) := cyclicFamily (fun (v : Fin n) => (⟨v.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))

theorem sharp_eight : (∀ F : Finset (Finset (Fin 8)), Valid univ F → F.card ≤ 36) ∧
    ∃ F : Finset (Finset (Fin 8)), Valid univ F ∧ F.card = 36 :=
  ⟨fun F => eight_bound univ F (by decide), balancedFamily 8, by unfold Valid; decide +kernel, by decide +kernel⟩

theorem sharp_nine : (∀ F : Finset (Finset (Fin 9)), Valid univ F → F.card ≤ 54) ∧
    ∃ F : Finset (Finset (Fin 9)), Valid univ F ∧ F.card = 54 :=
  ⟨fun F => nine_bound univ F (by decide), balancedFamily 9, by unfold Valid; decide +kernel, by decide +kernel⟩

#print axioms sharp_eight
#print axioms sharp_nine
end Tetrahedron

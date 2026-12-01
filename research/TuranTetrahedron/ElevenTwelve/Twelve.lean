import Cyclic

/-! Once the eleven-vertex bound is known, deletion is sharp on twelve vertices. -/
namespace Tetrahedron
open Finset
theorem twelve_from_eleven {V : Type*} [DecidableEq V] (h : Bound V 11 102) :
    Bound V 12 136 := delete_bound h (by decide)

theorem witness_twelve : Valid univ (balancedFamily 12) ∧ (balancedFamily 12).card=136 :=
  ⟨cyclic_valid _,by decide +kernel⟩
#print axioms witness_twelve
end Tetrahedron

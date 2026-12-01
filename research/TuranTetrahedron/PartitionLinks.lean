import Mathlib

namespace Tetrahedron
open Finset
variable {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Count link edges surviving the deletion of each block of a partition.
An edge internal to one block survives one more deletion than a crossing edge. -/
theorem partition_link_budget (L : Finset (Finset V)) (colour : V → I)
    (pairs : ∀ p∈L, p.card=2) (two : 2 ≤ Fintype.card I) {u : ℕ}
    (bounds : ∀ i : I, (L.filter (fun p => i∉p.image colour)).card ≤ u) :
    (Fintype.card I - 2)*L.card + (L.filter (fun p => (p.image colour).card=1)).card ≤
      Fintype.card I*u := by
  classical
  let r := fun (p : Finset V) (i : I) => i∉p.image colour
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=L) (t:=univ) r
  have one (p) (hp : p∈L) :
      ((univ : Finset I).bipartiteAbove r p).card =
      (Fintype.card I-2) + (if (p.image colour).card=1 then 1 else 0) := by
    have eq : (univ : Finset I).bipartiteAbove r p = univ \ p.image colour := by
      ext i
      simp [bipartiteAbove,r]
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ]
    obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp (pairs _ hp)
    by_cases colours : colour a=colour b
    · simp [colours]; omega
    · simp [colours]
  have bounded : ∑ i : I, (L.bipartiteBelow r i).card ≤ Fintype.card I*u := by
    calc
      _ ≤ ∑ _ : I, u := sum_le_sum (fun i _ => bounds i)
      _ = _ := by simp
  rw [←count,sum_congr rfl one,sum_add_distrib] at bounded
  simpa [Nat.mul_comm] using bounded

#print axioms partition_link_budget
end Tetrahedron

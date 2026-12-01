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

theorem ninety_forces_crossing (L : Finset (Finset V)) (colour : V → Fin 6)
    (pairs : ∀ p∈L, p.card=2) (large : 90 ≤ L.card)
    (bounds : ∀ i : Fin 6, (L.filter (fun p => i∉p.image colour)).card ≤ 60) :
    ∀ p∈L, (p.image colour).card ≠ 1 := by
  have budget := partition_link_budget L colour pairs (by decide) bounds
  simp only [Fintype.card_fin] at budget
  intro p hp mono
  have pos := card_pos.mpr (show (L.filter (fun p => (p.image colour).card=1)).Nonempty from
    ⟨p,mem_filter.mpr ⟨hp,mono⟩⟩)
  omega

/-- Each of a collection of pair-disjoint forbidden triangles consumes
a different available pair absent from the link. -/
theorem packed_missing_pairs {A L : Finset V} (sub : L⊆A) (packed : Finset (Finset V))
    (within : ∀ t∈packed, t⊆A) (miss : ∀ t∈packed, ¬ t⊆L)
    (separate : (packed : Set (Finset V)).PairwiseDisjoint id) :
    L.card + packed.card ≤ A.card := by
  classical
  by_cases nonempty : packed.Nonempty
  · obtain ⟨first,hfirst⟩ := nonempty
    obtain ⟨fallback,_,_⟩ := not_subset.mp (miss first hfirst)
    choose witness inFace absent using fun t ht => not_subset.mp (miss t ht)
    let pick (t : Finset V) := if h : t∈packed then witness t h else fallback
    have pick_on (t) (ht : t∈packed) : pick t=witness t ht := dif_pos ht
    have inject : packed.card ≤ (A \ L).card := by
      apply card_le_card_of_injOn pick
      · intro t ht
        change pick t ∈ A \ L
        rw [pick_on t ht]
        exact mem_sdiff.mpr ⟨within t ht (inFace t ht),absent t ht⟩
      · intro t ht u hu eq
        change pick t = pick u at eq
        rw [pick_on t ht,pick_on u hu] at eq
        by_contra diff
        exact disjoint_left.mp (separate ht hu diff) (inFace t ht) (eq.symm ▸ inFace u hu)
    rw [card_sdiff_of_subset sub] at inject
    have := card_le_card sub
    omega
  · simpa [not_nonempty_iff_eq_empty.mp nonempty] using card_le_card sub

#print axioms packed_missing_pairs
#print axioms ninety_forces_crossing
#print axioms partition_link_budget
end Tetrahedron

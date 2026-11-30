import OverlapOrbits

/-! # Exact overlap decomposition of the friendly-bisection second moment -/

namespace FriendlyGraph
open Finset Set
open scoped Classical

theorem overlap_nonempty {k : ℕ} (s : Finset (Fin (2*k))) (card : s.card=k) {j : ℕ} (hj : j≤k) :
    (overlapFiber s j).Nonempty := by
  apply Finset.card_pos.mp
  rw [overlap_card s card j hj]
  exact pow_pos (Nat.choose_pos hj) _

/-- All terms involve one fixed first side and one representative of each
overlap. The values of the joint probabilities are independent of the choice
of representatives. -/
theorem second_moment_overlap {k : ℕ} (m : ℝ) (s : Finset (Fin (2*k))) (card : s.card=k) :
    ∃ t : ℕ → Finset (Fin (2*k)), (∀ j≤k, t j∈overlapFiber s j) ∧
      momentTwo k m = (k.centralBinom:ℝ) *
        ∑ j∈range (k+1), (k.choose j:ℝ)^2 * graphMass (sideEvent s m ∩ sideEvent (t j) m) := by
  classical
  let t (j : ℕ) := if h : j≤k then (overlap_nonempty s card h).choose else s
  have rep (j : ℕ) (hj : j≤k) : t j∈overlapFiber s j := by
    simpa [t,hj] using (overlap_nonempty s card hj).choose_spec
  refine ⟨t,rep,?_⟩
  rw [fixed_second_moment m s card]
  congr 1
  let f (v : Finset (Fin (2*k))) := graphMass (sideEvent s m ∩ sideEvent v m)
  have maps : ∀ v∈halves k, (v∩s).card ∈ range (k+1) := by
    intro v _
    exact mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_card Finset.inter_subset_right).trans_eq card))
  change ∑ v∈halves k, f v = _
  rw [←sum_fiberwise_of_maps_to maps f]
  apply sum_congr rfl
  intro j hj
  have le := Nat.le_of_lt_succ (mem_range.mp hj)
  obtain ⟨ht,hi⟩ := mem_filter.mp (rep j le)
  calc ∑ v∈overlapFiber s j, f v = ∑ _v∈overlapFiber s j, f (t j) := by
          apply sum_congr rfl; intro v hv
          obtain ⟨h,eq⟩ := mem_filter.mp hv
          exact pair_law_from_overlap s v (t j) ((mem_powersetCard.mp h).2.trans (mem_powersetCard.mp ht).2.symm)
            (eq.trans hi.symm) m
       _ = _ := by simp [overlap_card s card j le,f]

#print axioms second_moment_overlap
end FriendlyGraph

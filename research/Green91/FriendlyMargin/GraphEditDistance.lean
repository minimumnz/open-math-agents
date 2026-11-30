import GraphSwitch
import GraphExpansion

/-! # Maximum-degree edit neighborhoods and friendly partitions -/

namespace FriendlyGraph
open Green91 Finset FriendlyExpansion
open scoped Classical

noncomputable def editedNeighbors {n : ℕ} (G H : SimpleGraph (Fin n)) (v : Fin n) :=
  univ.filter fun w => ¬ (G.Adj v w ↔ H.Adj v w)

/-- The closed ball relation for the maximum degree of the edge symmetric difference. -/
def editWithin {n : ℕ} (r : ℕ) (G H : SimpleGraph (Fin n)) : Prop :=
  ∀ v, (editedNeighbors G H v).card ≤ r

theorem edit_refl {n r : ℕ} (G : SimpleGraph (Fin n)) : editWithin r G G := by
  intro v; simp [editedNeighbors]

theorem edit_symm {n r : ℕ} {G H : SimpleGraph (Fin n)} (h : editWithin r G H) : editWithin r H G := by
  intro v; simpa [editedNeighbors,iff_comm] using h v

theorem edit_triangle {n a b : ℕ} {G H K : SimpleGraph (Fin n)}
    (left : editWithin a G H) (right : editWithin b H K) : editWithin (a+b) G K := by
  intro v
  have sub : editedNeighbors G K v ⊆ editedNeighbors G H v ∪ editedNeighbors H K v := by
    intro w hw
    simp only [editedNeighbors,mem_union,mem_filter,mem_univ,true_and] at hw ⊢
    tauto
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (left v) (right v)))

theorem margin_edit_bound {n : ℕ} (G H : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v : Fin n) :
    |friendliness G s v-friendliness H s v| ≤ ((editedNeighbors G H v).card : ℤ) := by
  classical
  have edge (w : Fin n) : |edgeSign G s v w-edgeSign H s v w| ≤
      if ¬ (G.Adj v w ↔ H.Adj v w) then (1:ℤ) else 0 := by
    unfold edgeSign
    by_cases e : G.Adj v w <;> by_cases f : H.Adj v w <;>
      by_cases same : (w∈s ↔ v∈s) <;> norm_num [e,f,same]
  simp only [signed_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have e := sum_le_sum (s := univ) (fun w _ => edge w)
  simpa [editedNeighbors,sum_ite] using e

theorem equipartition_under_edits {n r : ℕ} {G H : SimpleGraph (Fin n)} {margin : ℝ}
    (dist : editWithin r G H) (h : hasEquipartition G margin) : hasEquipartition H (margin-r) := by
  obtain ⟨s,card,good⟩ := (equipartition_iff G _).mp h
  refine (equipartition_iff H _).mpr ⟨s,card,fun v => ?_⟩
  have bound := (abs_le.mp (margin_edit_bound G H s v)).2
  have e : (friendliness G s v : ℝ) - (friendliness H s v : ℝ) ≤ r := by
    exact_mod_cast bound.trans (Int.ofNat_le.mpr (dist v))
  linarith [good v]

theorem iterated_margin {n r : ℕ} (margin : ℝ) (k : ℕ) :
    (expand (editWithin (n := n) r))^[k] {G | hasEquipartition G margin} ⊆
      {G | hasEquipartition G (margin-(k:ℝ)*r)} := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rintro H ⟨G,hG,hGH⟩
    have h := equipartition_under_edits hGH (ih hG)
    change hasEquipartition H _
    convert h using 1 <;> push_cast <;> ring

#print axioms iterated_margin
end FriendlyGraph

import GraphMargin

/-! # Local stability of friendly margins under balanced vertex switches -/

namespace FriendlyGraph
open Green91 Finset
open scoped Classical symmDiff

private noncomputable def edgeSign {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v w : Fin n) : ℤ :=
  if G.Adj v w then (if w∈s ↔ v∈s then 1 else -1) else 0

private theorem signed_sum {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v : Fin n) :
    friendliness G s v = ∑ w, edgeSign G s v w := by
  classical
  unfold friendliness
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,←sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  unfold edgeSign
  by_cases h : G.Adj v w <;> by_cases k : (w∈s ↔ v∈s) <;> simp [h,k]

private theorem vertex_error {n : ℕ} (G : SimpleGraph (Fin n)) (s U : Finset (Fin n))
    (v w : Fin n) :
    |edgeSign G (s ∆ U) v w - (if v∈U then -edgeSign G s v w else edgeSign G s v w)| ≤
      if G.Adj v w ∧ w∈U then 2 else 0 := by
  classical
  unfold edgeSign
  simp only [mem_symmDiff]
  by_cases e : G.Adj v w <;> by_cases a : v∈U <;> by_cases b : w∈U <;>
    by_cases c : v∈s <;> by_cases d : w∈s <;> norm_num [e,a,b,c,d]

theorem switch_error {n : ℕ} (G : SimpleGraph (Fin n)) (s U : Finset (Fin n)) (v : Fin n) :
    |friendliness G (s ∆ U) v - (if v∈U then -friendliness G s v else friendliness G s v)| ≤
      2*(degreeInto G U v : ℤ) := by
  classical
  have e := sum_le_sum (s := univ) (fun w _ => vertex_error G s U v w)
  have total : (∑ w : Fin n, if G.Adj v w ∧ w∈U then (2:ℤ) else 0) = 2*(degreeInto G U v : ℤ) := by
    simp [degreeInto,sum_ite, mul_comm]
  rw [total] at e
  simp only [signed_sum]
  by_cases hv : v∈U
  · simp only [hv,if_pos,←sum_neg_distrib,←sum_sub_distrib] at e ⊢
    exact (abs_sum_le_sum_abs _ _).trans e
  · simp only [if_neg hv,←sum_sub_distrib] at e ⊢
    exact (abs_sum_le_sum_abs _ _).trans e

theorem balanced_switch_card {n : ℕ} (s U : Finset (Fin n))
    (h : (U.filter (fun v => v∈s)).card = (U.filter (fun v => v∉s)).card) :
    (s ∆ U).card = s.card := by
  classical
  have eqn := card_filter_add_card_filter_not (s := s) (p := fun v => v∈U)
  have a : s.filter (fun v => v∈U) = U.filter (fun v => v∈s) := by ext; simp [and_comm]
  have b : s.filter (fun v => v∉U) = s \ U := by ext; simp
  have c : U.filter (fun v => v∉s) = U \ s := by ext; simp
  rw [a,b,h,c] at eqn
  rw [Finset.symmDiff_def,card_union_of_disjoint]
  · omega
  · exact disjoint_left.mpr (fun _ hs hu => (mem_sdiff.mp hu).2 (mem_sdiff.mp hs).1)

/-- Moving equally many vertices in both directions repairs all margins if
each retained vertex has enough positive surplus and each moved vertex has
enough negative surplus to absorb the changed contributions of its moved neighbors. -/
theorem repair_balanced {n : ℕ} {G : SimpleGraph (Fin n)} {s U : Finset (Fin n)} {h : ℤ}
    (card : s.card=n/2)
    (balance : (U.filter (fun v => v∈s)).card = (U.filter (fun v => v∉s)).card)
    (stay : ∀ v∉U, h+2*(degreeInto G U v : ℤ) ≤ friendliness G s v)
    (move : ∀ v∈U, friendliness G s v ≤ -h-2*(degreeInto G U v : ℤ)) :
    ∃ t : Finset (Fin n), t.card=n/2 ∧ ∀ v, h≤friendliness G t v := by
  refine ⟨s ∆ U,(balanced_switch_card s U balance).trans card,fun v => ?_⟩
  have e := (abs_le.mp (switch_error G s U v)).1
  by_cases hv : v∈U
  · rw [if_pos hv] at e; linarith [move v hv]
  · rw [if_neg hv] at e; linarith [stay v hv]

#print axioms switch_error
#print axioms repair_balanced
end FriendlyGraph

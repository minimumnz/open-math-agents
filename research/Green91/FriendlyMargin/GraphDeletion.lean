import GraphMargin

/-! # Removing the last vertex from a friendly graph bisection -/

namespace FriendlyGraph
open Green91 Finset
open scoped Classical

def restrictSide {n : ℕ} (s : Finset (Fin (n+1))) : Finset (Fin n) :=
  univ.filter fun v => v.castSucc ∈ s

@[simp] theorem mem_restrictSide {n : ℕ} {s : Finset (Fin (n+1))} {v : Fin n} :
    v∈restrictSide s ↔ v.castSucc∈s := by simp [restrictSide]

private theorem split_count {n : ℕ} (p : Fin (n+1) → Prop) [DecidablePred p] :
    (univ.filter p).card = (univ.filter fun i : Fin n => p i.castSucc).card +
      (if p (Fin.last n) then 1 else 0) := by
  simp only [card_filter]
  rw [Fin.sum_univ_castSucc]

theorem restrict_card {n : ℕ} (s : Finset (Fin (n+1))) :
    s.card = (restrictSide s).card + (if Fin.last n∈s then 1 else 0) := by
  simpa [restrictSide] using split_count (fun i => i∈s)

theorem friendliness_delete {n : ℕ} (G : SimpleGraph (Fin (n+1))) (s : Finset (Fin (n+1)))
    (v : Fin n) :
    let diff := friendliness G s v.castSucc - friendliness (G.comap Fin.castSucc) (restrictSide s) v
    diff = if G.Adj v.castSucc (Fin.last n) then
      (if Fin.last n∈s ↔ v.castSucc∈s then 1 else -1) else 0 := by
  classical
  dsimp only
  unfold friendliness
  rw [split_count (fun w => G.Adj v.castSucc w ∧ (w∈s ↔ v.castSucc∈s)),
      split_count (fun w => G.Adj v.castSucc w ∧ ¬ (w∈s ↔ v.castSucc∈s))]
  simp only [SimpleGraph.comap_adj,mem_restrictSide,Nat.cast_add]
  by_cases adj : G.Adj v.castSucc (Fin.last n) <;>
    by_cases same : (Fin.last n∈s ↔ v.castSucc∈s) <;> simp [adj,same]

/-- On 2k+2 vertices both sides have k+1 vertices. After deletion the two sides
have k and k+1 vertices, and every surviving margin decreases by at most one. -/
theorem delete_balanced {k : ℕ} {G : SimpleGraph (Fin ((2*k+1)+1))} {H : ℝ}
    (h : hasEquipartition G H) : hasEquipartition (G.comap Fin.castSucc) (H-1) := by
  classical
  obtain ⟨s,card,margin⟩ := (equipartition_iff G H).mp h
  let t := restrictSide s
  have size := restrict_card s
  have tc : t.card=k ∨ t.card=k+1 := by
    dsimp [t]; split_ifs at size <;> omega
  have bound (v : Fin (2*k+1)) : H-1 ≤ (friendliness (G.comap Fin.castSucc) t v : ℝ) := by
    have difference := friendliness_delete G s v
    dsimp only at difference
    have le : friendliness G s v.castSucc - friendliness (G.comap Fin.castSucc) t v ≤ 1 := by
      change _ - friendliness _ (restrictSide s) _ ≤ _
      rw [difference]; split_ifs <;> norm_num
    have e : (friendliness G s v.castSucc : ℝ) - (friendliness (G.comap Fin.castSucc) t v : ℝ) ≤ 1 := by
      exact_mod_cast le
    linarith [margin v.castSucc]
  apply (equipartition_iff _ _).mpr
  rcases tc with sm | big
  · exact ⟨t,by omega,bound⟩
  · exact ⟨tᶜ,by rw [card_compl,Fintype.card_fin]; omega,
      fun v => by simpa only [friendliness_compl] using bound v⟩

#print axioms friendliness_delete
#print axioms delete_balanced
end FriendlyGraph

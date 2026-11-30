import GraphEditDistance
import GraphProbability

/-! # Strict growth past one half for the fair labeled graph law -/

namespace FriendlyGraph
open Green91 Finset MeasureTheory Set FriendlyExpansion
open scoped Classical

private theorem one_edge {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    editWithin 1 G (G.deleteEdges {e}) := by
  intro v
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have eq {w : Fin n} (h : w∈editedNeighbors G (G.deleteEdges {e}) v) : s(v,w)=e := by
    simp only [editedNeighbors,Finset.mem_filter,Finset.mem_univ,true_and,SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff] at h
    tauto
  have p := (eq ha).trans (eq hb).symm
  simp at p; rcases p with h|⟨h,k⟩; exact h; exact k.trans h

private theorem no_boundary_constant {n : ℕ} {A : Set (SimpleGraph (Fin n))}
    (h : ∀ G H, editWithin 1 G H → (G∈A ↔ H∈A)) (G : SimpleGraph (Fin n)) :
    G∈A ↔ (⊥ : SimpleGraph (Fin n))∈A := by
  classical
  by_cases empty : G.edgeFinset=∅
  · rw [G.edgeFinset_eq_empty.mp empty]
  obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  let H := G.deleteEdges (↑({e} : Finset _) : Set _)
  have smaller : H.edgeFinset.card < G.edgeFinset.card := by
    simp only [H,SimpleGraph.edgeFinset_deleteEdges,Finset.sdiff_singleton_eq_erase]
    exact Finset.card_erase_lt_of_mem he
  exact (h G H (by simpa [H] using one_edge G e)).trans (no_boundary_constant h H)
termination_by G.edgeFinset.card
decreasing_by
  classical
  simp only [SimpleGraph.edgeFinset_deleteEdges,Finset.sdiff_singleton_eq_erase]
  exact Finset.card_erase_lt_of_mem he

theorem proper_family_growth {n r : ℕ} (hr : 1≤r) {A : Set (SimpleGraph (Fin n))}
    (nonempty : A.Nonempty) (proper : A ≠ univ) : A ⊂ expand (editWithin r) A := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun G h => ⟨G,h,edit_refl G⟩,?_⟩
  intro eqn
  have step {G H : SimpleGraph (Fin n)} (dist : editWithin 1 G H) (mem : G∈A) : H∈A := by
    rw [eqn]; exact ⟨G,mem,fun v => (dist v).trans hr⟩
  have constant := no_boundary_constant (A := A) (fun _ _ dist => ⟨step dist,step (edit_symm dist)⟩)
  obtain ⟨G,hG⟩ := nonempty
  exact proper (Set.eq_univ_of_forall (fun H => (constant H).mpr ((constant G).mp hG)))

noncomputable def graphMass {n : ℕ} (A : Set (SimpleGraph (Fin n))) : ℝ := (prob n (· ∈ A)).toReal

theorem graphMass_count {n : ℕ} (A : Set (SimpleGraph (Fin n))) :
    graphMass A = A.ncard * (2:ℝ)⁻¹^n.choose 2 := by
  unfold graphMass
  rw [prob_count,←Nat.card_coe_set_eq]
  simp

theorem graphMass_strict {n : ℕ} : StrictMono (@graphMass n) := by
  intro A B sub
  rw [graphMass_count,graphMass_count]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast Set.ncard_lt_ncard sub) (by positivity)

theorem graphMass_univ (n : ℕ) : graphMass (univ : Set (SimpleGraph (Fin n)))=1 := by
  simp [graphMass,prob]

theorem graphMass_compl {n : ℕ} (A : Set (SimpleGraph (Fin n))) : graphMass Aᶜ=1-graphMass A := by
  have sum := graphMass_univ n
  rw [graphMass_count] at sum
  rw [graphMass_count,graphMass_count]
  have hc := Set.ncard_add_ncard_compl A
  rw [Set.ncard_univ] at sum
  have cast : (A.ncard:ℝ)+(Aᶜ.ncard:ℝ)=Nat.card (SimpleGraph (Fin n)) := by exact_mod_cast hc
  rw [←cast,add_mul] at sum
  linarith

theorem graphMass_cross {n r : ℕ} (hr : 1≤r) (A : Set (SimpleGraph (Fin n)))
    (half : 1/2 ≤ graphMass A) : 1/2 < graphMass (expand (editWithin r) A) := by
  by_cases full : A=univ
  · have h := graphMass_strict.monotone (show A⊆expand (editWithin r) A from fun G m => ⟨G,m,edit_refl G⟩)
    rw [full,graphMass_univ] at h; rw [full]; linarith
  have ne : A.Nonempty := by
    by_contra! empty
    rw [empty,graphMass_count] at half
    simp at half
    norm_num at half
  exact half.trans_lt (graphMass_strict (proper_family_growth hr ne full))

#print axioms graphMass_cross
end FriendlyGraph

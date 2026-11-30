import EdgeChoice

/-! # Reversing many-choice graph expansions with a bounded-degree edit record -/

namespace FriendlyGraph
open Finset SimpleGraph
open scoped Classical

def recorded {n : ℕ} (G H R : SimpleGraph (Fin n)) : Prop :=
  ∀ a b, ¬(G.Adj a b ↔ H.Adj a b) → R.Adj a b

theorem record_step {n D : ℕ} (R : SimpleGraph (Fin n)) (u v : Fin n)
    (distinct : u≠v) (cap : ∀ w, R.degree w≤D) (hu : R.degree u<D) (hv : R.degree v<D) :
    (R ⊔ edge u v).edgeFinset.card ≤ R.edgeFinset.card+1 ∧
    ∀ w, (R ⊔ edge u v).degree w ≤ D := by
  classical
  constructor
  · by_cases adj : R.Adj u v
    · simp only [edgeFinset_card,←Nat.card_eq_fintype_card,R.sup_edge_of_adj adj]; omega
    · rw [R.card_edgeFinset_sup_edge adj distinct]
  · intro w
    rw [←card_neighborFinset_eq_degree,neighborFinset_sup]
    have one : ((edge u v).neighborFinset w).card≤1 := by
      apply card_le_one.mpr
      intro a ha b hb
      simp only [mem_neighborFinset,edge_adj] at ha hb
      grind
    by_cases touches : w=u ∨ w=v
    · have short : R.degree w<D := touches.elim (fun h => h ▸ hu) (fun h => h ▸ hv)
      have total := card_union_le (R.neighborFinset w) ((edge u v).neighborFinset w)
      rw [R.card_neighborFinset_eq_degree] at total
      omega
    · have none : (edge u v).neighborFinset w=∅ := by ext; simp [edge_adj]; tauto
      simpa [none] using cap w

/-- Every graph newly admitted at step i+1 has a graph of available edges.
For every candidate edge there is a predecessor differing at most on that edge. -/
def manyPredecessors {n : ℕ} (K : ℕ) (A B : Set (SimpleGraph (Fin n))) : Prop :=
  ∀ H∈B, H∈A ∨ ∃ C : SimpleGraph (Fin n), K≤C.edgeFinset.card ∧
    ∀ u v, C.Adj u v → ∃ G∈A, recorded G H (edge u v)

theorem follow_predecessors {n D K t : ℕ} (A : ℕ → Set (SimpleGraph (Fin n)))
    (options : ∀ i<t, manyPredecessors K (A i) (A (i+1)))
    {start H R : SimpleGraph (Fin n)} (mem : H∈A t) (old : recorded H start R)
    (cap : ∀ w, R.degree w≤D) (budget : 2*(R.edgeFinset.card+t)*n<K*D) :
    ∃ G∈A 0, editWithin D G start := by
  classical
  induction t generalizing H R with
  | zero =>
    refine ⟨H,mem,fun v => (Finset.card_le_card (t := R.neighborFinset v) ?_).trans (cap v)⟩
    intro w hw
    exact (R.mem_neighborFinset _ _).mpr (old v w (mem_filter.mp hw).2)
  | succ t ih =>
    have previous := fun i (hi : i<t) => options i (by omega)
    rcases options t (by omega) H mem with stay|⟨C,qty,choice⟩
    · exact ih previous stay old cap (lt_of_le_of_lt (by gcongr <;> omega) budget)
    have room : 2*R.edgeFinset.card*n<C.edgeFinset.card*D :=
      lt_of_le_of_lt (by gcongr <;> omega) (lt_of_lt_of_le budget (Nat.mul_le_mul_right _ qty))
    obtain ⟨u,v,adj,hu,hv⟩ := edge_choice R C room
    obtain ⟨G,good,step⟩ := choice u v adj
    obtain ⟨size,cap'⟩ := record_step R u v adj.ne cap hu hv
    apply ih previous good (R := R⊔edge u v) _ (by simpa only [←card_neighborSet_eq_degree,←Nat.card_eq_fintype_card] using cap')
    · apply lt_of_le_of_lt _ budget
      apply Nat.mul_le_mul_right n
      apply Nat.mul_le_mul_left 2
      simp only [edgeFinset_card,←Nat.card_eq_fintype_card] at size ⊢
      omega
    · intro a b different
      by_cases eq : G.Adj a b ↔ H.Adj a b
      · exact Or.inl (old a b (fun h => different (eq.trans h)))
      · exact Or.inr (step a b eq)

theorem many_choice_neighborhood {n D K t : ℕ} (A : ℕ → Set (SimpleGraph (Fin n)))
    (options : ∀ i<t, manyPredecessors K (A i) (A (i+1))) (budget : 2*t*n<K*D) :
    A t ⊆ FriendlyExpansion.expand (editWithin D) (A 0) := by
  intro H mem
  apply follow_predecessors A options mem (R := ⊥)
  · intro _ _ h; exact (h Iff.rfl).elim
  · simp
  · simpa [edgeFinset_card,←Nat.card_eq_fintype_card] using budget

#print axioms many_choice_neighborhood
end FriendlyGraph

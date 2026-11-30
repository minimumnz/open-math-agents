import EditRecord

/-! # Distinct degree budgets for interleaved classes of predecessor steps -/

namespace FriendlyGraph
open Finset SimpleGraph
open scoped Classical

noncomputable def classCount {ι : Type*} (color : ℕ → ι) (t : ℕ) (c : ι) :=
  ((range t).filter fun i => color i=c).card

theorem classCount_succ {ι : Type*} (color : ℕ → ι) (t : ℕ) (c : ι) :
    classCount color (t+1) c = classCount color t c + if color t=c then 1 else 0 := by
  classical
  by_cases eq : color t=c <;> simp [classCount,range_add_one,filter_insert,eq]

def recordsCover {ι : Type*} {n : ℕ} (H start : SimpleGraph (Fin n))
    (R : ι → SimpleGraph (Fin n)) : Prop :=
  ∀ a b, ¬(H.Adj a b ↔ start.Adj a b) → ∃ c, (R c).Adj a b

def editBudget (n K D steps : ℕ) : Prop :=
  (0<K ∧ steps≤D) ∨ 2*steps*n<K*D

theorem editBudget_mono {n K D a b : ℕ} (h : a≤b) (budget : editBudget n K D b) :
    editBudget n K D a := by
  rcases budget with ⟨pos,sparse⟩|dense
  · exact Or.inl ⟨pos,h.trans sparse⟩
  · exact Or.inr (lt_of_le_of_lt (by gcongr) dense)

private theorem follow_classes {ι : Type*} [Fintype ι] {n t : ℕ} (A : ℕ → Set (SimpleGraph (Fin n)))
    (color : ℕ → ι) (K D : ι → ℕ) (opt : ∀ i<t, manyPredecessors (K (color i)) (A i) (A (i+1)))
    {H start : SimpleGraph (Fin n)} (R : ι → SimpleGraph (Fin n)) (mem : H∈A t)
    (cover : recordsCover H start R) (caps : ∀ c v, (R c).degree v≤D c)
    (budget : ∀ c, editBudget n (K c) (D c) ((R c).edgeFinset.card+classCount color t c)) :
    ∃ G∈A 0, editWithin (∑ c, D c) G start := by
  classical
  induction t generalizing H R with
  | zero =>
    refine ⟨H,mem,fun v => ?_⟩
    have sub : editedNeighbors H start v ⊆ univ.biUnion (fun c => (R c).neighborFinset v) := by
      intro w hw
      obtain ⟨c,h⟩ := cover v w (mem_filter.mp hw).2
      exact mem_biUnion.mpr ⟨c,mem_univ _,((R c).mem_neighborFinset v w).mpr h⟩
    exact (card_le_card sub).trans ((card_biUnion_le ..).trans (sum_le_sum fun c _ => caps c v))
  | succ t ih =>
    have prev := fun i (hi : i<t) => opt i (by omega)
    have bu (c) := budget c
    simp only [classCount_succ] at bu
    have lower (c) : editBudget n (K c) (D c) ((R c).edgeFinset.card+classCount color t c) :=
      editBudget_mono (by omega) (bu c)
    rcases opt t (by omega) H mem with stay|⟨C,num,options⟩
    · exact ih prev R stay cover caps lower
    let c := color t
    obtain ⟨u,v,ok,hu,hv⟩ : ∃ u v, C.Adj u v ∧ (R c).degree u<D c ∧ (R c).degree v<D c := by
      have active := bu c
      simp only [show color t=c from rfl,ite_true] at active
      rcases active with ⟨pos,cap⟩|dense
      · obtain ⟨e,he⟩ := card_pos.mp (pos.trans_le num)
        induction e using Sym2.inductionOn with
        | _ u v =>
          refine ⟨u,v,by simpa using he,?_,?_⟩
          · have := (R c).degree_le_card_edgeFinset (v := u); omega
          · have := (R c).degree_le_card_edgeFinset (v := v); omega
      · apply edge_choice (R c) C
        exact lt_of_le_of_lt (by gcongr <;> omega) (dense.trans_le (Nat.mul_le_mul_right _ num))
    obtain ⟨G,good,step⟩ := options u v ok
    obtain ⟨size,cap⟩ := record_step (R c) u v ok.ne (caps c) hu hv
    let T (j : ι) := if j=c then R c ⊔ edge u v else R j
    apply ih prev T good
    · intro a b changed
      by_cases same : G.Adj a b ↔ H.Adj a b
      · obtain ⟨j,hj⟩ := cover a b (fun z => changed (same.trans z))
        refine ⟨j,?_⟩
        by_cases e : j=c
        · subst j; simpa [T] using (Or.inl hj : (R c ⊔ edge u v).Adj a b)
        · simpa [T,e] using hj
      · exact ⟨c,by simpa [T] using (Or.inr (step a b same) : (R c ⊔ edge u v).Adj a b)⟩
    · intro j w
      by_cases eq : j=c
      · subst j; simpa only [T,ite_true,←card_neighborSet_eq_degree,←Nat.card_eq_fintype_card] using cap w
      · simpa only [T,if_neg eq,←card_neighborSet_eq_degree,←Nat.card_eq_fintype_card] using caps j w
    · intro j
      by_cases eq : j=c
      · subst j
        have allowed := bu c
        simp only [show color t=c from rfl,ite_true] at allowed
        apply editBudget_mono _ allowed
        simp only [T,ite_true,edgeFinset_card,←Nat.card_eq_fintype_card] at size ⊢
        omega
      · simpa only [T,if_neg eq,edgeFinset_card,←Nat.card_eq_fintype_card] using lower j

/-- Each class may have its own number of available edges and its own cap.
Steps of different classes may occur in any order. -/
theorem class_neighborhood {ι : Type*} [Fintype ι] {n t : ℕ}
    (A : ℕ → Set (SimpleGraph (Fin n))) (color : ℕ → ι) (K D : ι → ℕ)
    (opt : ∀ i<t, manyPredecessors (K (color i)) (A i) (A (i+1)))
    (budget : ∀ c, editBudget n (K c) (D c) (classCount color t c)) :
    A t ⊆ FriendlyExpansion.expand (editWithin (∑ c, D c)) (A 0) := by
  intro H mem
  apply follow_classes A color K D opt (fun _ => ⊥) mem
  · intro _ _ h; exact (h Iff.rfl).elim
  · simp
  · simpa [edgeFinset_card,←Nat.card_eq_fintype_card] using budget

#print axioms class_neighborhood
end FriendlyGraph

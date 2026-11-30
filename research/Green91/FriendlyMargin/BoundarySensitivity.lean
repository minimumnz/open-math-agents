import ExpansionFromBoundary

/-! # Positive edge sensitivity of a permutation-invariant graph family -/

namespace FriendlyGraph
open SimpleGraph FriendlyExpansion
open scoped Classical

def edgeFlip {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : SimpleGraph (Fin n) where
  Adj a b := ¬(G.Adj a b ↔ (edge u v).Adj a b)
  symm := ⟨fun a b h => by simpa only [G.adj_comm b a,(edge u v).adj_comm b a] using h⟩
  loopless := ⟨fun _ => by simp⟩

theorem edgeFlip_comm {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    edgeFlip G u v=edgeFlip G v u := by ext; simp only [edgeFlip,edge_comm u v]

theorem edgeFlip_relabel {n : ℕ} (e : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (u v : Fin n) :
    edgeFlip (G.comap e) u v=(edgeFlip G (e u) (e v)).comap e := by
  ext a b; simp [edgeFlip,edge_adj,SimpleGraph.comap_adj]

def sensitivityGraph {n : ℕ} (A : Set (SimpleGraph (Fin n))) (H : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := u≠v ∧ edgeFlip H u v∈A
  symm := ⟨fun u v h => ⟨h.1.symm,by rw [edgeFlip_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def boundarySlice {n : ℕ} (A : Set (SimpleGraph (Fin n))) (k : ℕ) : Set (SimpleGraph (Fin n)) :=
  {H | H∉A ∧ k≤(sensitivityGraph A H).edgeFinset.card}

theorem sensitivity_relabel {n : ℕ} {A : Set (SimpleGraph (Fin n))} (inv : permInvariant A)
    (e : Equiv.Perm (Fin n)) (H : SimpleGraph (Fin n)) :
    sensitivityGraph A (H.comap e)=(sensitivityGraph A H).comap e := by
  ext u v
  change (u≠v ∧ edgeFlip (H.comap e) u v∈A) ↔ (e u≠e v ∧ edgeFlip H (e u) (e v)∈A)
  rw [edgeFlip_relabel,←inv e]; simp

theorem boundary_invariant {n : ℕ} {A : Set (SimpleGraph (Fin n))} (inv : permInvariant A) (k : ℕ) :
    permInvariant (boundarySlice A k) := by
  intro e H
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr (not_congr (inv e H))
  simp only [sensitivity_relabel inv e H,edgeFinset_card,←Nat.card_eq_fintype_card]
  have eq := (Iso.comap e (sensitivityGraph A H)).card_edgeFinset_eq
  simpa only [edgeFinset_card,←Nat.card_eq_fintype_card] using (show
      k≤(sensitivityGraph A H).edgeFinset.card ↔ k≤((sensitivityGraph A H).comap e).edgeFinset.card
      by rw [eq])

theorem boundary_predecessors {n : ℕ} (A : Set (SimpleGraph (Fin n))) (k : ℕ) :
    manyPredecessors k A (A∪boundarySlice A k) := by
  intro H mem
  rcases mem with stay|⟨_,size⟩
  · exact Or.inl stay
  · refine Or.inr ⟨sensitivityGraph A H,size,?_⟩
    intro u v good
    refine ⟨edgeFlip H u v,good.2,?_⟩
    intro a b diff
    change ¬(¬(_ ↔ _) ↔ _) at diff
    tauto

theorem boundary_mass {n : ℕ} (A : Set (SimpleGraph (Fin n))) (k : ℕ) :
    graphMass (A∪boundarySlice A k)=graphMass A+graphMass (boundarySlice A k) := by
  have disjoint : Disjoint A (boundarySlice A k) := Set.disjoint_left.mpr fun _ h b => b.1 h
  simp only [graphMass_count,Set.ncard_union_eq disjoint,Nat.cast_add,add_mul]

/-- A lower bound on the probability of having many returning edge flips in
one available class is sufficient for the whole doubling inequality. -/
theorem doubling_from_sensitivity {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} {ε : ℝ}
    (K D : ι → ℕ) (gain : ι → ℝ) (positive : ∀ c, 0<gain c)
    (bound : ∀ c (s : ℕ), (s:ℝ)<ε/gain c+1 → editBudget n (K c) (D c) s)
    (boundary : ∀ A : Set (SimpleGraph (Fin n)), permInvariant A → ε≤graphMass A → graphMass A<2*ε →
      ∃ c, gain c≤graphMass (boundarySlice A (K c)))
    (A : Set (SimpleGraph (Fin n))) (inv : permInvariant A) (start : ε≤graphMass A) :
    2*ε ≤ graphMass (expand (editWithin (∑ c, D c)) A) := by
  apply doubling_from_boundary K D gain positive bound _ A inv start
  intro B bi low high
  obtain ⟨c,b⟩ := boundary B bi low high
  refine ⟨c,B∪boundarySlice B (K c),fun e H => or_congr (bi e H) (boundary_invariant bi _ e H),
    ?_,boundary_predecessors B (K c)⟩
  rw [boundary_mass]; linarith

#print axioms doubling_from_sensitivity
end FriendlyGraph

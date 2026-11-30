import GraphEditBoundary

/-! # From doubling of invariant graph families to amplification of a friendly bisection -/

namespace FriendlyGraph
open Green91 Finset FriendlyExpansion Set
open scoped Classical

def permInvariant {n : ℕ} (A : Set (SimpleGraph (Fin n))) : Prop :=
  ∀ (e : Equiv.Perm (Fin n)) G, G∈A ↔ G.comap e∈A

private theorem edit_relabel {n r : ℕ} (e : Equiv.Perm (Fin n)) {G H : SimpleGraph (Fin n)}
    (h : editWithin r G H) : editWithin r (G.comap e) (H.comap e) := by
  intro v
  have eq : (editedNeighbors (G.comap e) (H.comap e) v).card = (editedNeighbors G H (e v)).card :=
    Finset.card_equiv e (fun i => by simp [editedNeighbors,SimpleGraph.comap_adj])
  exact eq.trans_le (h _)

private theorem invariant_of_forward {n : ℕ} {A : Set (SimpleGraph (Fin n))}
    (h : ∀ (e : Equiv.Perm (Fin n)) G, G∈A → G.comap e∈A) : permInvariant A := by
  intro e G
  refine ⟨h e G,fun m => ?_⟩
  have eq : (G.comap e).comap e.symm = G := by ext; simp
  exact eq ▸ h e.symm _ m

private theorem invariant_expand {n r : ℕ} (A : Set (SimpleGraph (Fin n))) (h : permInvariant A) :
    permInvariant (expand (editWithin r) A) := by
  apply invariant_of_forward
  rintro e H ⟨G,m,d⟩
  exact ⟨G.comap e,(h e G).mp m,edit_relabel e d⟩

theorem invariant_margin {n : ℕ} (m : ℝ) : permInvariant {G : SimpleGraph (Fin n) | hasEquipartition G m} := by
  apply invariant_of_forward
  intro e G h
  obtain ⟨s,card,good⟩ := (equipartition_iff G m).mp h
  let t := s.map e.symm.toEmbedding
  have mem (i : Fin n) : i∈t ↔ e i∈s := by simp [t]
  refine (equipartition_iff _ _).mpr ⟨t,by simpa [t] using card,fun v => ?_⟩
  have eq : friendliness (G.comap e) t v = friendliness G s (e v) := by
    unfold friendliness
    congr 1 <;> congr 1 <;> apply Finset.card_equiv e <;> intro i <;> simp [mem,SimpleGraph.comap_adj]
  rw [eq]; exact good _

/-- Proposition 2.3 written at one fixed graph order and edit radius. -/
def doublesInvariant (n r : ℕ) : Prop :=
  ∀ A : Set (SimpleGraph (Fin n)), permInvariant A → ∀ ε : ℝ, 0<ε → ε≤1/4 → ε≤graphMass A →
    2*ε ≤ graphMass (expand (editWithin r) A)

theorem invariant_boost {n r k : ℕ} (hr : 1≤r) (growth : doublesInvariant n r)
    {A : Set (SimpleGraph (Fin n))} (invariant : permInvariant A)
    {ε : ℝ} (size : 1/2 ≤ 2^k*ε) (start : ε ≤ graphMass A) :
    1-ε ≤ graphMass ((expand (editWithin r))^[2*k+1] A) := by
  have double (A : Set (SimpleGraph (Fin n))) (h : permInvariant A) :
      min (1/2) (2*graphMass A) ≤ graphMass (expand (editWithin r) A) := by
    by_cases pos : 0<graphMass A
    · by_cases small : graphMass A ≤ 1/4
      · exact (min_le_right _ _).trans (growth A h _ pos small le_rfl)
      · have g := growth A h (1/4) (by norm_num) le_rfl (le_of_not_ge small)
        exact (min_le_left _ _).trans (by linarith)
    · have g : 0 ≤ graphMass (expand (editWithin r) A) := ENNReal.toReal_nonneg
      exact (min_le_right _ _).trans (by linarith)
  have e := boost (R := editWithin (n := n) r) (ok := permInvariant)
    (fun _ _ d => edit_symm d) graphMass_strict.monotone graphMass_compl invariant_expand
    (fun _ h e G => not_congr (h e G)) double (fun A _ => graphMass_cross hr A)
    invariant k size start
  have count : k+(k+1)=2*k+1 := by omega
  rwa [count] at e

theorem margin_boost {n r k : ℕ} (hr : 1≤r) (growth : doublesInvariant n r)
    {m ε : ℝ} (size : 1/2 ≤ 2^k*ε) (start : ε ≤ graphMass {G : SimpleGraph (Fin n) | hasEquipartition G m}) :
    1-ε ≤ graphMass {G : SimpleGraph (Fin n) | hasEquipartition G (m-((2*k+1:ℕ):ℝ)*r)} := by
  have e := invariant_boost hr growth (invariant_margin m) size start
  exact e.trans (graphMass_strict.monotone (iterated_margin m _))

#print axioms margin_boost
end FriendlyGraph

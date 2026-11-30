import OverlapMultiplicity

/-! # The joint law of two balanced partitions depends only on their overlap -/

namespace FriendlyGraph
open Green91 Finset Set
open scoped Classical

private def cell {k : ℕ} (s t : Finset (Fin (2*k))) (v : Fin (2*k)) : Bool × Bool :=
  (decide (v∈s),decide (v∈t))

private theorem cell_card {k : ℕ} (s t : Finset (Fin (2*k))) (c : Bool × Bool) :
    Fintype.card {v // cell s t v = c} =
    (match c with
    | (true,true) => t∩s
    | (true,false) => s \ t
    | (false,true) => t \ s
    | (false,false) => (t∪s)ᶜ).card := by
  classical
  rw [Fintype.card_subtype]
  congr 1
  ext v
  obtain ⟨a,b⟩ := c
  cases a <;> cases b <;> simp [cell] <;> tauto

theorem pair_law_from_overlap {k : ℕ} (s t u : Finset (Fin (2*k)))
    (same : t.card=u.card) (size : (t∩s).card=(u∩s).card) (m : ℝ) :
    graphMass (sideEvent s m ∩ sideEvent t m)=graphMass (sideEvent s m ∩ sideEvent u m) := by
  classical
  have cards (c : Bool × Bool) : Fintype.card {v // cell s t v=c} = Fintype.card {v // cell s u v=c} := by
    rw [cell_card,cell_card]
    have dt := card_sdiff_add_card_inter t s
    have du := card_sdiff_add_card_inter u s
    have st := card_sdiff_add_card_inter s t
    have su := card_sdiff_add_card_inter s u
    rw [inter_comm s t] at st
    rw [inter_comm s u] at su
    have ut := card_union_add_card_inter t s
    have uu := card_union_add_card_inter u s
    rcases c with ⟨a,b⟩
    cases a <;> cases b <;> simp only [card_compl,Fintype.card_fin] <;> omega
  let within (c : Bool × Bool) := Fintype.equivOfCardEq (cards c)
  let e := (Equiv.sigmaFiberEquiv (cell s t)).symm.trans
    ((Equiv.sigmaCongrRight within).trans (Equiv.sigmaFiberEquiv (cell s u)))
  have preserve (v : Fin (2*k)) : cell s u (e v) = cell s t v :=
    (within (cell s t v) ⟨v,rfl⟩).2
  have side (v : Fin (2*k)) : v∈s ↔ e v∈s := by simpa [cell] using (congrArg Prod.fst (preserve v)).symm
  have other (v : Fin (2*k)) : v∈t ↔ e v∈u := by simpa [cell] using (congrArg Prod.snd (preserve v)).symm
  apply Eq.symm
  apply law_relabel e; intro G
  exact and_congr (relabel_event e side m G) (relabel_event e other m G)

#print axioms pair_law_from_overlap
end FriendlyGraph

import LatticeMoments

/-! # Counting the first moment at one fixed equipartition -/

namespace FriendlyGraph
open Green91 Finset Real Set
open scoped Classical

def sideEvent {n : ℕ} (s : Finset (Fin n)) (margin : ℝ) : Set (SimpleGraph (Fin n)) :=
  {G | ∀ v, margin ≤ (friendliness G s v : ℝ)}

noncomputable def graphPerm {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (SimpleGraph (Fin n)) where
  toFun G := G.comap e
  invFun G := G.comap e.symm
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

theorem equal_card_relabel {n : ℕ} {s t : Finset (Fin n)} (eq : s.card=t.card) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, i∈s ↔ e i∈t := by
  classical
  let S : Set (Fin n) := s
  let T : Set (Fin n) := t
  let a : S ≃ T := Fintype.equivOfCardEq (by simpa [S,T] using eq)
  let b : (Sᶜ:Set _) ≃ (Tᶜ:Set _) := Fintype.equivOfCardEq (by rw [Fintype.card_compl_set,Fintype.card_compl_set]; simp [S,T,eq])
  let e := (Equiv.Set.sumCompl S).symm.trans ((a.sumCongr b).trans (Equiv.Set.sumCompl T))
  refine ⟨e,fun i => ?_⟩
  by_cases hi : i∈S
  · have mem : e i∈T := by
      simp only [e,Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_mem hi,Equiv.sumCongr_apply,Sum.map_inl,Equiv.Set.sumCompl_apply_inl]
      exact (a ⟨i,hi⟩).2
    exact ⟨fun _ => mem,fun _ => hi⟩
  · have outside : e i∈Tᶜ := by
      simp only [e,Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_notMem hi,Equiv.sumCongr_apply,Sum.map_inr,Equiv.Set.sumCompl_apply_inr]
      exact (b ⟨i,hi⟩).2
    exact ⟨fun h => (hi h).elim,fun h => (outside h).elim⟩

theorem relabel_friendliness {n : ℕ} (e : Equiv.Perm (Fin n)) {s t : Finset (Fin n)}
    (mem : ∀ i, i∈s ↔ e i∈t) (G : SimpleGraph (Fin n)) (v : Fin n) :
    friendliness (G.comap e) s v = friendliness G t (e v) := by
  unfold friendliness
  congr 1 <;> congr 1 <;> apply Finset.card_equiv e <;> intro i <;> simp [mem,SimpleGraph.comap_adj]

theorem side_law {n : ℕ} {s t : Finset (Fin n)} (h : s.card=t.card) (m : ℝ) :
    graphMass (sideEvent s m)=graphMass (sideEvent t m) := by
  obtain ⟨e,mem⟩ := equal_card_relabel h
  have iff (G : SimpleGraph (Fin n)) : G∈sideEvent t m ↔ graphPerm e G∈sideEvent s m := by
    change (∀ v, _) ↔ ∀ v, m ≤ (friendliness (G.comap e) s v : ℝ)
    simp only [relabel_friendliness e mem]
    exact ⟨fun all v => all _,fun all v => by simpa using all (e.symm v)⟩
  have bij := (graphPerm e).subtypeEquiv iff
  rw [graphMass_count,graphMass_count]
  congr 2
  rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq]
  exact Nat.card_congr bij.symm

theorem fixed_first_moment {k : ℕ} (m : ℝ) (s : Finset (Fin (2*k))) (card : s.card=k) :
    momentOne k m = (k.centralBinom:ℝ)*graphMass (sideEvent s m) := by
  classical
  let sides := (Finset.univ : Finset (Fin (2*k))).powersetCard k
  let w : ℝ := (2:ℝ)⁻¹^((2*k).choose 2)
  have count (G : SimpleGraph (Fin (2*k))) : (witnessCount m G : ℝ) =
      ∑ t∈sides, if G∈sideEvent t m then (1:ℝ) else 0 := by
    have same : (Finset.univ.filter (fun t : Finset (Fin (2*k)) => t.card=(2*k)/2 ∧ ∀ v, m≤(friendliness G t v:ℝ))) =
        sides.filter (fun t => G∈sideEvent t m) := by
      ext t; simp only [sides,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powersetCard,Finset.subset_univ,Nat.mul_div_cancel_left _ (by decide : 0<2)]; rfl
    unfold witnessCount; rw [same,Finset.card_filter]; push_cast; rfl
  have atom (t : Finset (Fin (2*k))) : w*(∑ G, if G∈sideEvent t m then (1:ℝ) else 0)=graphMass (sideEvent t m) := by
    rw [graphMass_count]
    have eq : (sideEvent t m).ncard = (Finset.univ.filter (fun G => G∈sideEvent t m)).card := by
      rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [sum_ite,eq,w,mul_comm]
  change w*(∑ G, (witnessCount m G:ℝ))=_
  simp_rw [count]
  rw [sum_comm,mul_sum]
  calc _ = ∑ _t∈sides, graphMass (sideEvent s m) := by
             apply sum_congr rfl; intro t ht
             exact (atom t).trans (side_law ((mem_powersetCard.mp ht).2.trans card.symm) m)
       _ = _ := by simp [sides,Nat.centralBinom_eq_two_mul_choose]

#print axioms fixed_first_moment
end FriendlyGraph

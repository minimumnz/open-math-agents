import FixedPartition

/-! # Exact second moment as a sum of two-partition probabilities -/

namespace FriendlyGraph
open Green91 Finset Real Set
open scoped Classical

theorem law_relabel {n : ℕ} {A B : Set (SimpleGraph (Fin n))} (e : Equiv.Perm (Fin n))
    (h : ∀ G, G∈A ↔ graphPerm e G∈B) : graphMass A=graphMass B := by
  have bij := (graphPerm e).subtypeEquiv h
  rw [graphMass_count,graphMass_count]
  congr 2
  rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq]
  exact Nat.card_congr bij

theorem relabel_event {n : ℕ} (e : Equiv.Perm (Fin n)) {s t : Finset (Fin n)}
    (mem : ∀ i, i∈s ↔ e i∈t) (m : ℝ) (G : SimpleGraph (Fin n)) :
    G∈sideEvent t m ↔ graphPerm e G∈sideEvent s m := by
  change (∀ v, _) ↔ ∀ v, m ≤ (friendliness (G.comap e) s v : ℝ)
  simp only [relabel_friendliness e mem]
  exact ⟨fun all v => all _,fun all v => by simpa using all (e.symm v)⟩

def halves (k : ℕ) := (Finset.univ : Finset (Fin (2*k))).powersetCard k

noncomputable def pairRow {k : ℕ} (m : ℝ) (s : Finset (Fin (2*k))) :=
  ∑ t∈halves k, graphMass (sideEvent s m ∩ sideEvent t m)

theorem row_eq {k : ℕ} (m : ℝ) {s t : Finset (Fin (2*k))} (h : s.card=t.card) :
    pairRow m s=pairRow m t := by
  classical
  obtain ⟨e,mem⟩ := equal_card_relabel h
  unfold pairRow
  apply Finset.sum_equiv e.finsetCongr
  · intro u; simp [halves,Finset.mem_powersetCard,Equiv.finsetCongr]
  · intro u _
    apply Eq.symm
    apply law_relabel e
    intro G
    exact and_congr (relabel_event e mem m G)
      (relabel_event e (s := u) (t := e.finsetCongr u) (fun i => by simp [Equiv.finsetCongr]) m G)

private theorem count_as_sum {k : ℕ} (m : ℝ) (G : SimpleGraph (Fin (2*k))) :
    (witnessCount m G : ℝ) = ∑ t∈halves k, if G∈sideEvent t m then (1:ℝ) else 0 := by
  classical
  have e : (Finset.univ.filter fun s : Finset (Fin (2*k)) => s.card=(2*k)/2 ∧ ∀ v, m≤(friendliness G s v:ℝ)) =
        (halves k).filter (fun s => G∈sideEvent s m) := by
    ext t; simp only [halves,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powersetCard,
      Finset.subset_univ,Nat.mul_div_cancel_left _ (by decide : 0<2)]; rfl
  unfold witnessCount; rw [e,Finset.card_filter]; push_cast; rfl

private theorem indicator_mass {n : ℕ} (A : Set (SimpleGraph (Fin n))) :
    uniformMean (fun G => if G∈A then 1 else 0) = graphMass A := by
  classical
  have eq : A.ncard = (Finset.univ.filter (fun G => G∈A)).card := by
    rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [uniformMean,graphMass_count,eq,mul_comm]

theorem fixed_second_moment {k : ℕ} (m : ℝ) (s : Finset (Fin (2*k))) (card : s.card=k) :
    momentTwo k m = (k.centralBinom:ℝ)*pairRow m s := by
  classical
  let w : ℝ := (2:ℝ)⁻¹^((2*k).choose 2)
  let I (t : Finset (Fin (2*k))) (G : SimpleGraph (Fin (2*k))) : ℝ := if G∈sideEvent t m then 1 else 0
  have count (G : SimpleGraph (Fin (2*k))) : (witnessCount m G:ℝ)^2 =
      ∑ u∈halves k, ∑ v∈halves k, I u G * I v G := by
    rw [count_as_sum, sq, sum_mul]; apply sum_congr rfl
    intro u _; rw [mul_sum]
  have entry (u v : Finset (Fin (2*k))) : w*(∑ G, I u G * I v G)=graphMass (sideEvent u m ∩ sideEvent v m) := by
    rw [←indicator_mass]
    unfold uniformMean w; congr 1; apply sum_congr rfl
    intro G _
    by_cases a : G∈sideEvent u m <;> by_cases b : G∈sideEvent v m <;> simp [I,a,b]
  change w*(∑ G : SimpleGraph (Fin (2*k)), (witnessCount m G:ℝ)^2)=_
  simp_rw [count]
  rw [sum_comm,mul_sum]
  calc _ = ∑ u∈halves k, pairRow m u := by
             apply sum_congr rfl; intro u _
             rw [sum_comm,mul_sum]
             exact sum_congr rfl (fun v _ => entry u v)
       _ = ∑ _u∈halves k, pairRow m s := by
             apply sum_congr rfl; intro u hu
             exact row_eq m ((mem_powersetCard.mp hu).2.trans card.symm)
       _ = _ := by simp [halves,Nat.centralBinom_eq_two_mul_choose]

#print axioms fixed_second_moment
end FriendlyGraph

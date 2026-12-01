import BalancedConstruction

namespace Tetrahedron.Construction
open Finset
variable {V : Type*} [DecidableEq V]

def editDegree (A : Finset (Finset V)) (p : Finset V) : ℕ :=
  (A.filter (fun t => p⊆t)).card

private theorem overlap_count (A : Finset (Finset V)) (q : Finset V) :
    (A.filter (fun t => ((q.powersetCard 2).filter (· ⊆ t)).Nonempty)).card ≤
      ∑ p∈q.powersetCard 2, editDegree A p := by
  apply le_trans (card_le_card (t:=(q.powersetCard 2).biUnion (fun p => A.filter (fun t => p⊆t))) ?_)
  · exact card_biUnion_le
  · intro t ht
    obtain ⟨mem,p,hp⟩ := mem_filter.mp ht
    obtain ⟨inQ,inT⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨p,inQ,mem_filter.mpr ⟨mem,inT⟩⟩

/-- Weighted pair-overlap bound for any comparison with a balanced cyclic system. -/
theorem weighted_edit_bound {k : ℕ} (c : Fin (3*k) → Fin 3) {F : Finset (Finset (Fin (3*k)))}
    (balanced : ∀ i, (profile c univ i).card=k) (h : Valid univ F) :
    (F \ cyclicFamily c).card*k ≤ ∑ q∈cyclicFamily c \ F,
      ∑ p∈q.powersetCard 2, editDegree (F \ cyclicFamily c) p := by
  let A := F \ cyclicFamily c
  let D := cyclicFamily c \ F
  let overlaps := fun (t q : Finset (Fin (3*k))) => ((q.powersetCard 2).filter (· ⊆ t)).Nonempty
  have lower (t) (ht : t∈A) : k ≤ (D.bipartiteAbove overlaps t).card := by
    obtain ⟨hf,hc⟩ := mem_sdiff.mp ht
    obtain ⟨j,lim⟩ := forced_pair_neighbors c h hf hc
    simpa [D,Finset.bipartiteAbove,overlaps,balanced] using lim
  calc
    A.card*k = ∑ _t∈A, k := by simp
    _ ≤ ∑ t∈A, (D.bipartiteAbove overlaps t).card := sum_le_sum lower
    _ = ∑ q∈D, (A.bipartiteBelow overlaps q).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow overlaps
    _ ≤ _ := sum_le_sum (fun q _ => overlap_count A q)

/-- Some deleted triple must have total new-edge pair degree strictly above k. -/
theorem heavy_deleted_triple {k : ℕ} (hk : 0<k) (c : Fin (3*k) → Fin 3) {F : Finset (Finset (Fin (3*k)))}
    (balanced : ∀ i, (profile c univ i).card=k) (h : Valid univ F) (above : (cyclicFamily c).card<F.card) :
    ∃ q∈cyclicFamily c \ F, k < ∑ p∈q.powersetCard 2, editDegree (F \ cyclicFamily c) p := by
  have transfer := weighted_edit_bound c balanced h
  have a := card_sdiff_add_card_inter F (cyclicFamily c)
  have b := card_sdiff_add_card_inter (cyclicFamily c) F
  rw [inter_comm (cyclicFamily c) F] at b
  have strict : (cyclicFamily c \ F).card*k < (F \ cyclicFamily c).card*k :=
    Nat.mul_lt_mul_of_pos_right (by omega) hk
  by_contra! small
  have cap := sum_le_sum small
  exact (not_le_of_gt strict) (transfer.trans (by simpa using cap))

theorem counterexample_has_concentrated_pair {k : ℕ} (hk : 0<k) (c : Fin (3*k) → Fin 3)
    {F : Finset (Finset (Fin (3*k)))} (balanced : ∀ i, (profile c univ i).card=k)
    (h : Valid univ F) (above : (cyclicFamily c).card<F.card) :
    ∃ p : Finset (Fin (3*k)), p.card=2 ∧ k < 3*editDegree (F \ cyclicFamily c) p := by
  obtain ⟨q,hq,heavy⟩ := heavy_deleted_triple hk c balanced h above
  have size : q.card=3 := (mem_powersetCard.mp (mem_filter.mp (mem_sdiff.mp hq).1).1).2
  by_contra! small
  have weighted : ∑ p∈q.powersetCard 2, 3*editDegree (F \ cyclicFamily c) p ≤
      ∑ _p∈q.powersetCard 2, k :=
    sum_le_sum (fun p hp => small p (mem_powersetCard.mp hp).2)
  rw [←mul_sum] at weighted
  simp [card_powersetCard,size] at weighted
  omega

#print axioms weighted_edit_bound
#print axioms heavy_deleted_triple
#print axioms counterexample_has_concentrated_pair
end Tetrahedron.Construction

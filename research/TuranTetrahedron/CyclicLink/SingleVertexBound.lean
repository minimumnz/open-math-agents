import CoreCount

namespace CyclicLinkBound
open Finset

/-- One-vertex edits, allowing arbitrary deletions of cyclic core triples.
The objective counts every retainable old triple and each selected link pair. -/
theorem single_vertex_bound (k : ℕ) (c : Fin (3*k) → Fin 3)
    (bal : ∀ i, (univ.filter (fun v => c v=i)).card=k) (x : Fin (3*k))
    (L : Finset (Finset (Fin (3*k)))) (pairs : L ⊆ (univ.erase x).powersetCard 2) :
    2*((((univ.erase x).powersetCard 3).filter (fun t =>
      cyclicTriple c t ∧ ¬t.powersetCard 2 ⊆ L)).card + L.card) ≤ k^2*(5*k-3) := by
  classical
  let O := oldCore c x
  let K := ((univ.erase x).powersetCard 3).filter (fun t =>
      cyclicTriple c t ∧ ¬t.powersetCard 2 ⊆ L)
  change 2*(K.card+L.card) ≤ _
  have small (hk : k ≤ 1) : 2*(K.card+L.card) ≤ k^2*(5*k-3) := by
    have one : k=1 := by have := x.isLt; omega
    subst k
    have old : (univ.erase x).card = 2 := by simp
    have ka : K.card ≤ ((univ.erase x).powersetCard 3).card := card_le_card (filter_subset ..)
    have la := card_le_card pairs
    rw [card_powersetCard,old] at ka la
    change K.card ≤ 0 at ka
    change L.card ≤ 1 at la
    change 2*(K.card+L.card) ≤ 2
    omega
  by_cases hk : 2 ≤ k
  · have sub : K ⊆ O := by
      intro t ht
      simpa [O,oldCore] using And.intro (mem_powersetCard.mp (mem_filter.mp ht).1) (mem_filter.mp ht).2.1
    have nonempty (t) (ht : t∈O) : (t.powersetCard 2).Nonempty := by
      have h : t.card = 3 := by
        simp [O,oldCore] at ht
        exact ht.1.2
      exact powersetCard_nonempty.mpr (by omega)
    obtain ⟨R,rl,valid,cost⟩ := repair_link O K (fun t => t.powersetCard 2) L nonempty
      (fun t ht => (mem_filter.mp ht).2.2)
    have link := deficient_link hk c bal x R (rl.trans pairs) valid
    have count := CoreCount.old_size hk c bal x
    have part := card_sdiff_add_card_eq_card sub
    have paid : K.card + L.card ≤ O.card + R.card := by omega
    have paidZ : (K.card:ℤ) + L.card ≤ (O.card:ℤ) + R.card := by exact_mod_cast paid
    change 2*(O.card:ℤ) ≤ _ at count
    zify [show 3 ≤ 5*k by omega]
    linarith
  · exact small (by omega)

#print axioms single_vertex_bound
end CyclicLinkBound

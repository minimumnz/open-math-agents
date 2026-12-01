import WitnessPacking
import SeparatedTriples
import SingleVertexBound

namespace Tetrahedron.Construction
open Finset

private theorem covered_bound {k : ℕ} (c : Fin (3*k) → Fin 3)
    (bc : ∀ i, (profile c univ i).card=k) {F : Finset (Finset (Fin (3*k)))}
    (h : Valid univ F) (x : Fin (3*k)) (cover : ∀ t∈F, x∉t → pattern c t) :
    2*F.card ≤ k^2*(5*k-3) := by
  classical
  have triple (t) (ht : t∈F) := (h.1 t ht).2
  have free (K) (size : K.card=4) := h.2 K (subset_univ _) size
  let L := ((univ.erase x).powersetCard 2).filter (fun p => insert x p ∈ F)
  have fits : L ⊆ (univ.erase x).powersetCard 2 := filter_subset _ _
  have contained : F ⊆ (((univ.erase x).powersetCard 3).filter (fun t => CyclicLinkBound.cyclicTriple c t ∧ ¬ t.powersetCard 2 ⊆ L)) ∪ L.image (insert x) := by
    intro t ht
    by_cases hx : x ∈ t
    · apply mem_union_right
      apply mem_image.mpr
      refine ⟨t.erase x, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro v hv
        exact mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩
      · rw [card_erase_of_mem hx, triple t ht]
      · simpa [insert_erase hx] using ht
      · exact insert_erase hx
    · apply mem_union_left
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨?_, triple t ht⟩, cover t ht hx, ?_⟩
      · intro v hv
        exact mem_erase.mpr ⟨fun eq => hx (eq ▸ hv), mem_univ _⟩
      · intro triangle
        apply free (insert x t) (by simp [hx, triple t ht])
        intro s hs
        obtain ⟨sub, size⟩ := mem_powersetCard.mp hs
        by_cases xs : x ∈ s
        · have inc : s.erase x ⊆ t := by
            intro v hv
            exact (mem_insert.mp (sub (mem_of_mem_erase hv))).resolve_left (mem_erase.mp hv).1
          have two : (s.erase x).card = 2 := by rw [card_erase_of_mem xs, size]
          have edge := (mem_filter.mp (triangle (mem_powersetCard.mpr ⟨inc,two⟩))).2
          simpa [insert_erase xs] using edge
        · have inc : s ⊆ t := by
            intro v hv
            exact (mem_insert.mp (sub hv)).resolve_left (fun eq => xs (eq ▸ hv))
          have eq := eq_of_subset_of_card_le inc (by rw [size, triple t ht])
          simpa [eq] using ht
  have bound := (card_le_card contained).trans (card_union_le _ _)
  have imageBound : (L.image (insert x)).card ≤ L.card := card_image_le
  exact (Nat.mul_le_mul_left 2 (bound.trans (Nat.add_le_add_left imageBound _))).trans
    (CyclicLinkBound.single_vertex_bound k c bc x L fits)

/-- Compared with every balanced colouring, a strict counterexample loses
at least 2k−2 cyclic triples and changes at least 4k−3 triples in total. -/
theorem edit_distance_lower_bound {k : ℕ} (hk : 2 ≤ k) (c : Fin (3*k) → Fin 3)
    (bal : ∀ i, (profile c univ i).card=k) {F : Finset (Finset (Fin (3*k)))}
    (h : Valid univ F) (above : k^2*(5*k-3) < 2*F.card) :
    2*k ≤ (cyclicFamily c \ F).card + 2 ∧
    4*k ≤ (F \ cyclicFamily c).card + (cyclicFamily c \ F).card + 3 := by
  classical
  let A := F \ cyclicFamily c
  have miss (v : Fin (3*k)) : ∃ t∈A, v∉t := by
    by_contra! common
    apply (Nat.not_le_of_lt above) (covered_bound c bal h v ?_)
    intro t ht vt
    by_contra bad
    have out : t∉cyclicFamily c := fun mem => bad (mem_filter.mp mem).2
    exact vt (common t (mem_sdiff.mpr ⟨ht,out⟩))
  have a0 := miss ⟨0,by omega⟩
  obtain ⟨t,ht,s,hs,sep⟩ := Edits.separated (a0.imp (fun _ h => h.1))
    (fun t ht => (h.1 t (mem_sdiff.mp ht).1).2) miss (by
      intro K sz full
      exact h.2 K (subset_univ _) sz (full.trans sdiff_subset))
  have ne : t ≠ s := by
    rintro rfl
    rw [inter_self, (h.1 t (mem_sdiff.mp ht).1).2] at sep
    omega
  have inc : ({t,s} : Finset _) ⊆ F \ cyclicFamily c := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro ht hs
  have ov : ∀ e∈({t,s} : Finset _), ∀ f∈({t,s} : Finset _), e≠f → (e∩f).card ≤ 1 := by
    simp only [mem_insert,mem_singleton]
    rintro e (rfl|rfl) f (rfl|rfl) hne <;> first | contradiction | exact sep | simpa [inter_comm] using sep
  have pack := packing_bound c bal h {t,s} inc 1 (by decide) ov
  have lower : 2*k ≤ (cyclicFamily c \ F).card + 2 := by simpa [ne] using pack
  have upper := (cyclic_upper hk c).1
  have ca := card_sdiff_add_card_inter F (cyclicFamily c)
  have cb := card_sdiff_add_card_inter (cyclicFamily c) F
  rw [inter_comm (cyclicFamily c) F] at cb
  exact ⟨lower,by omega⟩

#print axioms edit_distance_lower_bound
end Tetrahedron.Construction

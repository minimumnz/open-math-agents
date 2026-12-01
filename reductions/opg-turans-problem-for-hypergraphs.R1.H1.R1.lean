import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1

-- Reduction opg-turans-problem-for-hypergraphs.R1.H1.R1 of step opg-turans-problem-for-hypergraphs.R1.H1
-- Credit: @minimumnz

namespace OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1

open Finset

/-- Bound the link graph plus the cyclic core triples it leaves available. -/
def H1 : Prop :=
  ∀ (n : ℕ) (c : Fin (3 * n) → Fin 3), (∀ i, (univ.filter (fun v => c v = i)).card = n) → ∀ (x : Fin (3 * n))
    (L : Finset (Finset (Fin (3 * n)))), L ⊆ (univ.erase x).powersetCard 2 →
    2 * ((((univ.erase x).powersetCard 3).filter (fun t => ((∀ i, (t.filter (fun v => c v = i)).card = 1) ∨
          ∃ i, (t.filter (fun v => c v = i)).card = 2 ∧
            (t.filter (fun v => c v = i + 1)).card = 1) ∧ ¬ t.powersetCard 2 ⊆ L)).card + L.card) ≤ n ^ 2 * (5 * n - 3)

/-- The residual case has a noncyclic triple surviving every single vertex
deletion for every balanced three-colouring. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin (3 * n)))),
    (∀ e ∈ F, e.card = 3) →
    (∀ K : Finset (Fin (3 * n)), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) →
    (∀ c : Fin (3 * n) → Fin 3, (∀ i, (univ.filter (fun v => c v = i)).card = n) → ∀ x : Fin (3 * n),
      ∃ t ∈ F, x ∉ t ∧ ¬ ((∀ i, (t.filter (fun v => c v = i)).card = 1) ∨
          ∃ i, (t.filter (fun v => c v = i)).card = 2 ∧
            (t.filter (fun v => c v = i + 1)).card = 1)) →
    2 * F.card ≤ n ^ 2 * (5 * n - 3)

theorem main : H1 → H2 → OMA.R_opg_turans_problem_for_hypergraphs_R1.H1 := by
  classical
  intro graph residual n F triple free
  by_cases h : ∀ c : Fin (3 * n) → Fin 3, (∀ i, (univ.filter (fun v => c v = i)).card = n) → ∀ x : Fin (3 * n),
      ∃ t ∈ F, x ∉ t ∧ ¬ ((∀ i, (t.filter (fun v => c v = i)).card = 1) ∨
          ∃ i, (t.filter (fun v => c v = i)).card = 2 ∧
            (t.filter (fun v => c v = i + 1)).card = 1)
  · exact residual n F triple free h
  push_neg at h
  obtain ⟨c, bc, x, cover⟩ := h
  let L := ((univ.erase x).powersetCard 2).filter (fun p => insert x p ∈ F)
  have fits : L ⊆ (univ.erase x).powersetCard 2 := filter_subset _ _
  have contained : F ⊆ (((univ.erase x).powersetCard 3).filter (fun t => ((∀ i, (t.filter (fun v => c v = i)).card = 1) ∨
          ∃ i, (t.filter (fun v => c v = i)).card = 2 ∧
            (t.filter (fun v => c v = i + 1)).card = 1) ∧ ¬ t.powersetCard 2 ⊆ L)) ∪ L.image (insert x) := by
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
    (graph n c bc x L fits)

end OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1

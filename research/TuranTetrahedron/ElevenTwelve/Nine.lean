import Seven

/-! The seven-vertex covering certificate propagates the sharp bound to eight and nine. -/
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]
theorem transport_bound {n b : ℕ}
    (hfin : ∀ F : Finset (Finset (Fin n)), Valid univ F → F.card ≤ b) : Bound V n b := by
  classical
  intro S F sz h
  let g := (S.equivFinOfCardEq sz).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have whole : univ.map g = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,_,rfl⟩ := mem_map.mp hy
      exact ((S.equivFinOfCardEq sz).symm x).property
    · intro hy
      refine mem_map.mpr ⟨S.equivFinOfCardEq sz ⟨y,hy⟩,mem_univ _,?_⟩
      simp [g]
  let P := ((univ : Finset (Fin n)).powersetCard 3).filter (fun t => t.map g ∈ F)
  have eq : P.map (mapEmbedding g).toEmbedding = F := by
    ext e
    constructor
    · intro he; obtain ⟨t,ht,rfl⟩ := mem_map.mp he; exact (mem_filter.mp ht).2
    · intro he
      have member := mem_powersetCard.mpr (h.1 e he)
      rw [←whole,powersetCard_map] at member
      obtain ⟨t,ht,rfl⟩ := mem_map.mp member
      exact mem_map.mpr ⟨t,mem_filter.mpr ⟨ht,he⟩,rfl⟩
  rw [←eq,card_map]
  apply hfin
  constructor
  · intro e he; exact mem_powersetCard.mp (mem_filter.mp he).1
  · intro K _ ks full
    apply h.2 (K.map g) (whole ▸ map_subset_map.mpr (subset_univ K)) (by simpa using ks)
    rw [powersetCard_map,←eq]
    exact map_subset_map.mpr full

theorem seven_bound : Bound V 7 23 := transport_bound seven_upper
theorem eight_bound : Bound V 8 36 := delete_bound (seven_bound (V:=V)) (by decide)
theorem nine_bound : Bound V 9 54 := delete_bound (eight_bound (V:=V)) (by decide)
#print axioms nine_bound
end Tetrahedron

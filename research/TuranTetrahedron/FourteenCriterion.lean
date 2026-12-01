import BalancedConstruction

/-! A finite link criterion for fourteen vertices, and the sharp consequence for fifteen. -/
namespace Tetrahedron
open Finset

/-- A 174-edge deletion on thirteen vertices permits at most 46 new triples
precisely when every set of pairs hitting its edges has size at least 32. -/
def terminal_link_bound : Prop := ∀ B : Family, Valid (range 13) B → B.card=174 →
  ∀ M ⊆ pairsAt 13, (∀ t∈B, ∃ p∈t.powersetCard 2, p∈M) → 32≤M.card

theorem fourteen_from_links (previous : Bound ℕ 13 174) (endpoints : terminal_link_bound) :
    Bound ℕ 14 220 := by
  intro S F sz h
  have rough : F.card ≤ 221 := delete_bound previous (by decide) S F sz h
  by_contra! large
  have size : F.card=221 := by omega
  -- Relabel onto the first fourteen naturals, placing a dense deletion last.
  let i := (S.equivFinOfCardEq sz).symm.toEmbedding.trans (Function.Embedding.subtype (·∈S))
  have rangeI : univ.map i = S := by
    ext y
    constructor
    · intro hy; obtain ⟨v,_,rfl⟩ := mem_map.mp hy; exact ((S.equivFinOfCardEq sz).symm v).property
    · intro hy; exact mem_map.mpr ⟨S.equivFinOfCardEq sz ⟨y,hy⟩,mem_univ _,by simp [i]⟩
  let P := ((univ : Finset (Fin 14)).powersetCard 3).filter (fun t => t.map i ∈ F)
  have repr : P.map (mapEmbedding i).toEmbedding=F := by
    ext t
    constructor
    · intro ht; obtain ⟨p,hp,rfl⟩ := mem_map.mp ht; exact (mem_filter.mp hp).2
    · intro ht
      have inside := mem_powersetCard.mpr (h.1 t ht)
      rw [←rangeI,powersetCard_map] at inside
      obtain ⟨p,hp,rfl⟩ := mem_map.mp inside
      exact mem_map.mpr ⟨p,mem_filter.mpr ⟨hp,ht⟩,rfl⟩
  have ok : Valid univ P := by
    refine ⟨fun _ ht => mem_powersetCard.mp (mem_filter.mp ht).1,?_⟩
    intro K _ ks full
    apply h.2 (K.map i) (rangeI ▸ map_subset_map.mpr (subset_univ K)) (by simpa using ks)
    rw [powersetCard_map,←repr]
    exact map_subset_map.mpr full
  let j := Fin.valEmbedding (n:=14)
  let G := P.map (mapEmbedding j).toEmbedding
  have v : Valid (range 14) G := by
    have r : univ.map j=range 14 := by decide
    exact r ▸ mapped_valid ok j
  have sg : G.card=221 := by
    rw [←repr,card_map] at size
    simpa [G] using size
  obtain ⟨x,hx,dense⟩ := heavy_vertex (b:=173) v (by rw [card_range,sg]; decide)
  let g := Equiv.swap x 13
  have fix : fixes 14 g := swaps_fix 14 [(x,13)] (by simpa using mem_range.mp hx)
  let A := relabel g G
  have av : Valid (range (13+1)) A := relabel_valid v fix
  let B := deleteAt A 13
  have bv : Valid (range 13) B := by simpa [B,range_add_one] using omit_valid av 13
  have bs : B.card=174 := by
    have le := previous _ _ (card_range 13) bv
    have z : deleteAt A 13=relabel g (deleteAt G x) := Equiv.swap_apply_left x 13 ▸ relabel_delete g G x
    have eq : B.card=(deleteAt G x).card := by change (deleteAt A 13).card=_; rw [z]; simp [relabel]
    omega
  let M := absentLink 13 A
  have budget := link_size av
  have ms : M.card=31 := by
    rw [linkMask,card_image_of_injective _ code_inj] at budget
    change M.card+A.card=B.card+(13:ℕ).choose 2 at budget
    have ac : A.card=221 := by simpa [A,relabel] using sg
    rw [bs,ac,show (13:ℕ).choose 2=78 by decide] at budget; omega
  have need := endpoints B bv bs M (filter_subset _ _) (by
    intro t ht
    obtain ⟨tf,absent⟩ := mem_filter.mp ht
    by_contra! none
    have loc := local_bound av tf (x:=13) (by decide)
    rw [if_neg absent] at loc
    have all : (t.powersetCard 2).filter (fun p => completes A p 13) = t.powersetCard 2 := by
      apply filter_eq_self.mpr
      intro p hp
      have sub := (mem_powersetCard.mp hp).1
      have inside : p∈pairsAt 13 := mem_powersetCard.mpr ⟨sub.trans (bv.1 t ht).1,(mem_powersetCard.mp hp).2⟩
      exact ⟨fun h13 => absent (sub h13),by
        by_contra out
        exact none p hp (mem_filter.mpr ⟨inside,out⟩)⟩
    rw [all,card_powersetCard,(av.1 t tf).2] at loc; contradiction)
  omega

theorem fifteen_from_fourteen {V : Type*} [DecidableEq V] (h : Bound V 14 220) : Bound V 15 275 :=
  delete_bound h (by decide)
set_option maxHeartbeats 0 in
theorem fifteen_attained : Valid univ (balancedFamily 15) ∧ (balancedFamily 15).card=275 :=
  ⟨cyclic_valid _,by decide +kernel⟩
set_option maxHeartbeats 0 in
theorem fourteen_attained : Valid univ (balancedFamily 14) ∧ (balancedFamily 14).card=220 :=
  ⟨cyclic_valid _,by decide +kernel⟩
theorem density_from_fourteen {V : Type*} [DecidableEq V] (h : Bound V 14 220) {n : ℕ} (hn : 15≤n) :
    Bound V n (55*n.choose 3/91) :=
  propagate_density (s:=15) (by decide) (by decide) (fifteen_from_fourteen h) hn

#print axioms fourteen_attained
#print axioms fifteen_attained
#print axioms density_from_fourteen
#print axioms fourteen_from_links
#print axioms fifteen_from_fourteen
end Tetrahedron

import SevenData
import Deletion

/-! Every hypothetical 24-edge family supplies a covering instance within both budgets. -/
namespace Tetrahedron
open Finset
abbrev triples7 := (univ : Finset V7).powersetCard 3

theorem budget_instance (F : Finset (Finset V7)) (h : Valid univ F)
    (many : 24 ≤ F.card) (base : 14 ≤ (F.filter fun t => 6 ∉ t).card) :
    possible 11 6 (data7.map Prod.snd) = true := by
  let M := triples7 \ F
  have sub : F ⊆ triples7 := fun t ht => mem_powersetCard.mpr ⟨subset_univ _,(h.1 t ht).2⟩
  apply possible_of_cover (M.image encode)
  · apply card_image_le.trans
    dsimp [M]; rw [card_sdiff_of_subset sub,show triples7.card=35 by decide]; omega
  · rw [filter_image]
    apply card_image_le.trans
    have eq : M.filter (fun t => encode t < 64) =
        (triples7.filter (fun t => 6 ∉ t)) \ (F.filter (fun t => 6 ∉ t)) := by
      ext t; simp [M,low_code]; tauto
    rw [eq,card_sdiff_of_subset (filter_subset_filter _ sub),
      show (triples7.filter (fun t => 6 ∉ t)).card=20 by decide]
    omega
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    obtain ⟨sz,codes⟩ := data_correct a ha
    have absent := h.2 a.1 (subset_univ _) sz
    obtain ⟨t,ht,out⟩ := not_subset.mp absent
    have mt : t ∈ M := mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp ht).2⟩,out⟩
    exact ⟨encode t,mem_image_of_mem _ mt,codes t ht⟩

theorem heavy_deletion (F : Finset (Finset V7)) (h : Valid univ F) (many : 24 ≤ F.card) :
    ∃ x : V7, 14 ≤ (F.filter (fun t => x ∉ t)).card := by
  by_contra! small
  have count := card_nsmul_le_card_nsmul (s:=F) (t:=(univ : Finset V7))
    (fun (e : Finset V7) (x : V7) => x ∉ e) (m:=(4:ℕ)) (n:=(13:ℕ)) (by
      intro e he
      have eq : (univ : Finset V7).bipartiteAbove (fun (t : Finset V7) (x : V7) => x ∉ t) e = univ \ e := by ext; simp
      rw [eq,card_sdiff_of_subset (subset_univ _),(h.1 e he).2]; decide) (by
      intro x _; change (F.filter (fun t => x ∉ t)).card ≤ 13; have := small x; omega)
  simp at count
  omega

theorem rename_valid (F : Finset (Finset V7)) (h : Valid univ F) (g : Equiv.Perm V7) :
    Valid univ (F.map g.finsetCongr.toEmbedding) := by
  constructor
  · intro e he
    obtain ⟨t,ht,rfl⟩ := mem_map.mp he
    exact ⟨subset_univ _,by simpa using (h.1 t ht).2⟩
  · intro K _ size full
    apply h.2 (K.map g.symm.toEmbedding) (subset_univ _) (by simpa using size)
    intro t ht
    have mem : g.finsetCongr t ∈ K.powersetCard 3 := by
      rw [mem_powersetCard] at ht ⊢
      refine ⟨?_,by simpa using ht.2⟩
      have := (map_subset_map (f:=g.toEmbedding)).mpr ht.1
      simpa [map_map] using this
    have eq := full mem
    exact (mem_map.mp eq).elim fun s ⟨hs,he⟩ => g.finsetCongr.injective he ▸ hs

theorem seven_implies_cover (F : Finset (Finset V7)) (h : Valid univ F) (many : 24 ≤ F.card) :
    possible 11 6 (data7.map Prod.snd) = true := by
  obtain ⟨x,base⟩ := heavy_deletion F h many
  let g := Equiv.swap x (6:V7)
  apply budget_instance _ (rename_valid F h g) (by simpa using many)
  rw [filter_map,card_map]
  change 14 ≤ (F.filter fun t => 6 ∉ g.finsetCongr t).card
  suffices eq : (F.filter fun t => 6 ∉ g.finsetCongr t) = F.filter fun t => x ∉ t by rwa [eq]
  ext t
  have test : 6 ∈ g.finsetCongr t ↔ x ∈ t := by
    change 6 ∈ t.map g.toEmbedding ↔ x ∈ t
    rw [mem_map]
    constructor
    · rintro ⟨y,hy,eq⟩
      have same : y=x := g.injective (eq.trans (Equiv.swap_apply_left x 6).symm)
      exact same ▸ hy
    · exact fun hx => ⟨x,hx,Equiv.swap_apply_left x 6⟩
  simp only [mem_filter,test]
end Tetrahedron

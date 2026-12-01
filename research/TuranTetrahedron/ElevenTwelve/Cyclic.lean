import Sharp
import ExactTen

/-! The cyclic three-part construction is tetrahedron-free for arbitrary class sizes. -/
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]

def pattern (c : V → Fin 3) (t : Finset V) : Prop :=
    (∀ i : Fin 3, (t.filter (fun x => c x=i)).card=1) ∨
    ∃ i : Fin 3, (t.filter (fun x => c x=i)).card=2 ∧ (t.filter (fun x => c x=i+1)).card=1
instance (c : V → Fin 3) (t : Finset V) : Decidable (pattern c t) := by unfold pattern; infer_instance

theorem color_obstruction (c : Fin 4 → Fin 3) :
    ∃ p ∈ (univ : Finset (Fin 4)).powersetCard 3, ¬ pattern c p := by
  revert c
  decide +kernel

theorem pattern_map {U : Type*} [DecidableEq U] (e : U ↪ V) (c : V → Fin 3) (p : Finset U) :
    pattern c (p.map e) ↔ pattern (c ∘ e) p := by simp [pattern,filter_map,Function.comp_def]

theorem valid_pattern {S : Finset V} {F : Finset (Finset V)} (c : V → Fin 3)
    (edges : ∀ t∈F, t⊆S ∧ t.card=3 ∧ pattern c t) : Valid S F := by
  refine ⟨fun t ht => ⟨(edges t ht).1,(edges t ht).2.1⟩,?_⟩
  intro K _ ks full
  let e := (K.equivFinOfCardEq ks).symm.toEmbedding.trans (Function.Embedding.subtype (·∈K))
  obtain ⟨p,hp,bad⟩ := color_obstruction (c ∘ e)
  have sub : p.map e ⊆ K := by
    intro x hx; obtain ⟨y,_,rfl⟩ := mem_map.mp hx; exact ((K.equivFinOfCardEq ks).symm y).property
  have size : (p.map e).card=3 := by rw [card_map]; exact (mem_powersetCard.mp hp).2
  exact bad ((pattern_map e c p).mp (edges _ (full (mem_powersetCard.mpr ⟨sub,size⟩))).2.2)

theorem cyclic_valid {n : ℕ} (c : Fin n → Fin 3) : Valid univ (cyclicFamily c) :=
  valid_pattern c fun t ht => ⟨subset_univ _,(mem_powersetCard.mp (mem_filter.mp ht).1).2,(mem_filter.mp ht).2⟩
#print axioms cyclic_valid
end Tetrahedron

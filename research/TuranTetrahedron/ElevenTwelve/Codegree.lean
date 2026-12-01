import Deletion

/-! Pair codegrees and a finite upper bound for tetrahedron-free triple systems. -/
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {F : Finset (Finset V)}

def completes (F : Finset (Finset V)) (p : Finset V) (x : V) := x ∉ p ∧ insert x p ∈ F
instance (p : Finset V) (x : V) : Decidable (completes F p x) := by unfold completes; infer_instance

theorem incident_eq (h : Valid S F) {p : Finset V} (hp : p.card=2) :
    (S.filter (completes F p)).card = (F.filter (p ⊆ ·)).card := by
  apply card_bij (fun x _ => insert x p)
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2.2,subset_insert _ _⟩
  · intro x hx y hy eq
    have this : x ∈ insert y p := eq ▸ mem_insert_self x p
    exact (mem_insert.mp this).resolve_right (mem_filter.mp hx).2.1
  · intro e he
    obtain ⟨hf,sub⟩ := mem_filter.mp he
    have size : (e \ p).card = 1 := by rw [card_sdiff_of_subset sub,(h.1 e hf).2,hp]
    obtain ⟨x,hx⟩ := card_eq_one.mp size
    have xmem : x ∈ e ∧ x ∉ p := mem_sdiff.mp (hx ▸ mem_singleton_self x)
    have restore : insert x p = e := by
      ext y
      constructor
      · intro hy; rcases mem_insert.mp hy with rfl|hy; exact xmem.1; exact sub hy
      · intro hy
        by_cases yp : y ∈ p
        · exact mem_insert_of_mem yp
        · have yz := mem_sdiff.mpr ⟨hy,yp⟩
          rw [hx,mem_singleton] at yz
          simp [yz]
    exact ⟨x,mem_filter.mpr ⟨(h.1 e hf).1 xmem.1,xmem.2,restore ▸ hf⟩,restore⟩

theorem local_bound (h : Valid S F) {e : Finset V} (he : e ∈ F) {x : V} (hx : x ∈ S) :
    ((e.powersetCard 2).filter (fun p => completes F p x)).card ≤ if x ∈ e then 1 else 2 := by
  obtain ⟨es,size⟩ := h.1 e he
  split_ifs with xe
  · apply le_trans (card_le_card (t:={e.erase x}) ?_) (by simp)
    intro p hp
    obtain ⟨hp,ne,_⟩ := mem_filter.mp hp
    obtain ⟨sub,ps⟩ := mem_powersetCard.mp hp
    exact mem_singleton.mpr (eq_of_subset_of_card_le (fun y hy => mem_erase.mpr
      ⟨fun eq => ne (eq ▸ hy),sub hy⟩) (by rw [card_erase_of_mem xe,size,ps]))
  · by_contra! tooMany
    have all := eq_of_subset_of_card_le (filter_subset (fun p => completes F p x) (e.powersetCard 2))
      (by simp [card_powersetCard,size,Nat.choose]; omega)
    apply h.2 (insert x e) (insert_subset hx es) (by rw [card_insert_of_notMem xe,size])
    intro t ht
    obtain ⟨sub,ts⟩ := mem_powersetCard.mp ht
    by_cases xt : x ∈ t
    · have tp : t.erase x ∈ e.powersetCard 2 := mem_powersetCard.mpr ⟨fun y hy =>
        (mem_insert.mp (sub (mem_of_mem_erase hy))).resolve_left (ne_of_mem_erase hy),
        by rw [card_erase_of_mem xt,ts]⟩
      rw [←all] at tp
      simpa [insert_erase xt] using (mem_filter.mp tp).2.2
    · have te := eq_of_subset_of_card_le (s:=t) (t:=e) (fun y hy =>
        (mem_insert.mp (sub hy)).resolve_left (fun eq => xt (eq ▸ hy))) (by omega)
      exact te ▸ he
end Tetrahedron

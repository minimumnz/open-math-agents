import Mathlib

namespace Tetrahedron.Edits
open Finset
variable {V : Type*} [DecidableEq V]

/-- A pairwise two-intersecting family of triples with empty common intersection
contains a tetrahedron. -/
theorem separated {A : Finset (Finset V)} (nonempty : A.Nonempty)
    (sizes : ∀ e∈A, e.card=3) (miss : ∀ v, ∃ e∈A, v∉e)
    (free : ∀ K : Finset V, K.card=4 → ¬ K.powersetCard 3 ⊆ A) :
    ∃ e∈A, ∃ f∈A, (e ∩ f).card ≤ 1 := by
  classical
  by_contra! pairwise
  obtain ⟨e,he⟩ := nonempty
  have se := sizes e he
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < e.card)
  obtain ⟨f,hf,vf⟩ := miss v
  have sf := sizes f hf
  have ef : (e ∩ f).card = 2 := by
    have low := pairwise e he f hf
    have strict : e ∩ f ⊂ e := ssubset_iff_of_subset inter_subset_left |>.mpr ⟨v,hv,by simp [vf]⟩
    have upper := card_lt_card strict
    omega
  let K := e ∪ f
  have sizeK : K.card=4 := by
    have := card_union_add_card_inter e f
    unfold K
    omega
  apply free K sizeK
  intro q hq
  obtain ⟨qK,sq⟩ := mem_powersetCard.mp hq
  have rest : (K \ q).card = 1 := by rw [card_sdiff_of_subset qK,sizeK,sq]
  obtain ⟨y,hy⟩ := card_eq_one.mp rest
  have yin : y∈K \ q := by simp [hy]
  obtain ⟨yK,yq⟩ := mem_sdiff.mp yin
  have qeq : K.erase y = q := by
    apply eq_of_subset_of_card_le
    · intro z hz
      by_contra zq
      have hz' : z ∈ K \ q := mem_sdiff.mpr ⟨(mem_erase.mp hz).2,zq⟩
      exact (mem_erase.mp hz).1 (by simpa [hy] using hz')
    · rw [card_erase_of_mem yK,sizeK,sq]
  have face {t : Finset V} (ht : t∈A) (yt : y∉t) (tk : t⊆K) : q∈A := by
    have sub : t⊆K.erase y := fun z hz => mem_erase.mpr ⟨fun eq => yt (eq ▸ hz), tk hz⟩
    rw [qeq] at sub
    have same := eq_of_subset_of_card_le sub (by rw [sq,sizes _ ht])
    exact same ▸ ht
  by_cases ye : y∈e
  · by_cases yf : y∈f
    · obtain ⟨t,ht,yt⟩ := miss y
      apply face ht yt
      have low1 := pairwise t ht e he
      have low2 := pairwise t ht f hf
      have sub : (t ∩ e) ∩ (t ∩ f) ⊆ (e ∩ f).erase y := by
        intro z hz
        simp only [mem_inter] at hz
        exact mem_erase.mpr ⟨fun eq => yt (eq ▸ hz.1.1),mem_inter.mpr ⟨hz.1.2,hz.2.2⟩⟩
      have small := card_le_card sub
      rw [card_erase_of_mem (mem_inter.mpr ⟨ye,yf⟩),ef] at small
      have incl := card_union_add_card_inter (t ∩ e) (t ∩ f)
      have ts := sizes t ht
      have subT : (t ∩ e) ∪ (t ∩ f) ⊆ t := union_subset inter_subset_left inter_subset_left
      have same := eq_of_subset_of_card_le subT (by omega)
      rw [← same]
      exact union_subset (inter_subset_right.trans subset_union_left) (inter_subset_right.trans subset_union_right)
    · exact face hf yf subset_union_right
  · exact face he ye subset_union_left

#print axioms separated
end Tetrahedron.Edits

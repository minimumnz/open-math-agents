import Mathlib

namespace CyclicLinkBound
open Finset
variable {T P : Type*} [DecidableEq T] [DecidableEq P]

/-- Every missing old obstruction costs at most one deletion in the link.
For triple systems, faces t is the set of three pairs in the old triple t. -/
theorem repair_link (old kept : Finset T) (faces : T → Finset P) (link : Finset P)
    (nonempty : ∀ t∈old, (faces t).Nonempty)
    (compatible : ∀ t∈kept, ¬faces t ⊆ link) :
    ∃ repaired ⊆ link, (∀ t∈old, ¬faces t ⊆ repaired) ∧
      link.card ≤ repaired.card + (old \ kept).card := by
  classical
  let active := old.filter (fun t => faces t ⊆ link)
  have inside : active ⊆ old \ kept := by
    intro t ht
    obtain ⟨ho,full⟩ := mem_filter.mp ht
    exact mem_sdiff.mpr ⟨ho,fun hk => compatible t hk full⟩
  let pick (t : active) : P := (nonempty t (mem_filter.mp t.prop).1).choose
  have picked (t : active) : pick t ∈ faces t := Exists.choose_spec (nonempty t (mem_filter.mp t.prop).1)
  let cuts := active.attach.image pick
  have cost : cuts.card ≤ (old \ kept).card := by
    calc
      _ ≤ active.attach.card := card_image_le
      _ = active.card := card_attach
      _ ≤ _ := card_le_card inside
  have inlink : cuts ⊆ link := by
    intro p hp
    obtain ⟨t,_,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp t.prop).2 (picked t)
  refine ⟨link \ cuts,sdiff_subset,?_,?_⟩
  · intro t ht full
    have member : t∈active := mem_filter.mpr ⟨ht,full.trans sdiff_subset⟩
    let e : active := ⟨t,member⟩
    have hc : pick e ∈ cuts := mem_image_of_mem _ (mem_attach _ _)
    exact (mem_sdiff.mp (full (picked e))).2 hc
  · have eq := card_sdiff_of_subset inlink
    have le := card_le_card inlink
    omega

/-- Once the complete-core link bound is known, this counts the new incident
triples against all missing triples of the candidate cyclic construction. -/
theorem incident_additions_le_deletions (old kept : Finset T) (faces : T → Finset P)
    (link canonical : Finset P) (nonempty : ∀ t∈old, (faces t).Nonempty)
    (compatible : ∀ t∈kept, ¬faces t ⊆ link)
    (sharp : ∀ L ⊆ link, (∀ t∈old, ¬faces t ⊆ L) → L.card ≤ canonical.card) :
    (link \ canonical).card ≤ (canonical \ link).card + (old \ kept).card := by
  obtain ⟨L,sub,valid,cost⟩ := repair_link old kept faces link nonempty compatible
  have bound := sharp L sub valid
  have a := card_sdiff_add_card_inter link canonical
  have b := card_sdiff_add_card_inter canonical link
  rw [inter_comm canonical link] at b
  omega


/-- Reusing a single pair p repairs all missing old triangles containing it.
Those triangles contribute at most one to the repair cost. -/
theorem shared_pair_bound (old kept : Finset T) (faces : T → Finset P)
    (link canonical : Finset P) (p : P) (nonempty : ∀ t∈old, (faces t).Nonempty)
    (compatible : ∀ t∈kept, ¬faces t ⊆ link)
    (sharp : ∀ L ⊆ link, (∀ t∈old, ¬faces t ⊆ L) → L.card ≤ canonical.card) :
    (link \ canonical).card + ((old \ kept).filter (fun t => p∈faces t)).card ≤
      (canonical \ link).card + (old \ kept).card + 1 := by
  classical
  let fixed := kept ∪ old.filter (fun t => p∈faces t)
  have ok : ∀ t∈fixed, ¬faces t ⊆ link.erase p := by
    intro t ht sub
    rcases mem_union.mp ht with hk|hp
    · exact compatible _ hk (sub.trans (erase_subset _ _))
    · exact (notMem_erase _ _) (sub (mem_filter.mp hp).2)
  obtain ⟨L,sub,hL,cost⟩ := repair_link old fixed faces (link.erase p) nonempty ok
  have lim := sharp L (sub.trans (erase_subset _ _)) hL
  have remain : old \ fixed = (old \ kept).filter (fun t => p∉faces t) := by
    ext t
    simp [fixed]
    tauto
  rw [remain] at cost
  have part := card_filter_add_card_filter_not (s:=old \ kept) (fun t => p∈faces t)
  have a := card_sdiff_add_card_inter link canonical
  have b := card_sdiff_add_card_inter canonical link
  rw [inter_comm canonical link] at b
  by_cases hp : p∈link
  · rw [card_erase_of_mem hp] at cost
    omega
  · rw [erase_eq_of_notMem hp] at cost
    omega

#print axioms repair_link
#print axioms incident_additions_le_deletions
#print axioms shared_pair_bound
end CyclicLinkBound

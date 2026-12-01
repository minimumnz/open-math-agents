import Chain
import Codegree
import CoverProof

/-! Recover an extension from its old triples and its missing link pairs. -/
namespace Tetrahedron
open Finset
abbrev Family := Finset (Finset ℕ)
def code (p : Finset ℕ) := ∑ i ∈ p, 2^i
theorem code_inj : Function.Injective code := geomSum_injective (by decide)
def pairsAt (n : ℕ) := (range n).powersetCard 2
def absentLink (n : ℕ) (F : Family) := (pairsAt n).filter (fun p => insert n p ∉ F)
def addLink (n : ℕ) (B : Family) (M : Finset ℕ) :=
  B ∪ (((pairsAt n).filter (fun p => code p ∉ M)).image (insert n))
def linkMask (n : ℕ) (F : Family) := (absentLink n F).image code

theorem link_partition {n : ℕ} {F : Family} (h : Valid (range (n+1)) F) :
    addLink n (deleteAt F n) (linkMask n F) = F := by
  ext t
  simp only [addLink,mem_union,deleteAt,mem_filter,mem_image]
  constructor
  · rintro (⟨ht,_⟩|⟨p,⟨hp,notabs⟩,rfl⟩)
    · exact ht
    · by_contra no
      exact notabs (mem_image_of_mem code (mem_filter.mpr ⟨hp,no⟩))
  · intro ht
    by_cases nt : n∈t
    · right
      have pair : t.erase n ∈ pairsAt n := mem_powersetCard.mpr ⟨fun i hi => mem_range.mpr (by
        have a := mem_range.mp ((h.1 t ht).1 (mem_of_mem_erase hi)); have b := ne_of_mem_erase hi; omega),
        by rw [card_erase_of_mem nt,(h.1 t ht).2]⟩
      refine ⟨t.erase n,⟨pair,?_⟩,insert_erase nt⟩
      intro bad
      obtain ⟨p,hp,eq⟩ := mem_image.mp bad
      have same := code_inj eq
      have out := (mem_filter.mp hp).2
      rw [same,insert_erase nt] at out
      exact out ht
    · exact Or.inl ⟨ht,nt⟩

theorem link_size {n : ℕ} {F : Family} (h : Valid (range (n+1)) F) :
    (linkMask n F).card + F.card = (deleteAt F n).card + n.choose 2 := by
  let M := linkMask n F
  let P := (pairsAt n).filter (fun p => code p ∉ M)
  have discr : Disjoint (deleteAt F n) (P.image (insert n)) := by
    apply disjoint_left.mpr
    intro t ht inimg
    obtain ⟨p,_,rfl⟩ := mem_image.mp inimg
    exact (mem_filter.mp ht).2 (mem_insert_self _ _)
  have inj : Set.InjOn (insert n) (↑P : Set (Finset ℕ)) := by
    intro p hp q hq eq
    have outside {s} (hs : s∈P) : n∉s := fun hn =>
      (Nat.lt_irrefl n) (mem_range.mp ((mem_powersetCard.mp (mem_filter.mp hs).1).1 hn))
    simpa [outside hp,outside hq] using congrArg (fun z : Finset ℕ => z.erase n) eq
  have eq : P = pairsAt n \ absentLink n F := by
    ext p; simp [P,M,linkMask,code_inj.eq_iff]
  have sz := congrArg Finset.card (link_partition h)
  change (deleteAt F n ∪ P.image (insert n)).card = F.card at sz
  rw [card_union_of_disjoint discr,card_image_of_injOn inj,eq,card_sdiff_of_subset (show absentLink n F ⊆ pairsAt n from filter_subset _ _)] at sz
  rw [linkMask,card_image_of_injective _ code_inj]
  have bound := card_le_card (filter_subset (fun p => insert n p ∉ F) (pairsAt n))
  change (absentLink n F).card ≤ (pairsAt n).card at bound
  have ps : (pairsAt n).card=n.choose 2 := by simp [pairsAt]
  omega

theorem link_hits {n : ℕ} {F : Family} (h : Valid (range (n+1)) F)
    (cs : List CoverProof.Clause)
    (face : ∀ c∈cs, ∃ t∈deleteAt F n, ∀ p∈t.powersetCard 2, code p∈c) :
    CoverProof.Hits (linkMask n F) cs := by
  intro c hc
  obtain ⟨t,ht,faces⟩ := face c hc
  obtain ⟨tf,nt⟩ := mem_filter.mp ht
  have loc := local_bound h tf (x:=n) (mem_range.mpr (by omega))
  rw [if_neg nt] at loc
  by_contra! none
  have all : (t.powersetCard 2).filter (fun p => completes F p n) = t.powersetCard 2 := by
    apply filter_eq_self.mpr
    intro p hp
    have sub := (mem_powersetCard.mp hp).1
    refine ⟨fun hn => nt (sub hn),?_⟩
    by_contra out
    have pin : p∈pairsAt n := mem_powersetCard.mpr ⟨fun i hi => mem_range.mpr (by
      have inside := sub hi
      have := mem_range.mp ((h.1 t tf).1 inside)
      have ne : i≠n := fun eq => nt (eq ▸ inside)
      omega),(mem_powersetCard.mp hp).2⟩
    exact none (code p) (mem_image_of_mem code (mem_filter.mpr ⟨pin,out⟩)) (faces p hp)
  rw [all,card_powersetCard,(h.1 t tf).2] at loc
  contradiction
end Tetrahedron

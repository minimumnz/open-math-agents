import Rebuild

/-! Relabelling and lifting classified extremal deletions. -/
namespace Tetrahedron
open Finset
def relabel (g : Equiv.Perm ℕ) (F : Family) := F.map g.finsetCongr.toEmbedding
def fixes (n : ℕ) (g : Equiv.Perm ℕ) := ∀ i : ℕ, n ≤ i → g i = i
def isCopy (n : ℕ) (F G : Family) := ∃ g : Equiv.Perm ℕ, fixes n g ∧ relabel g F = G

theorem relabel_comp (g h : Equiv.Perm ℕ) (F : Family) :
    relabel h (relabel g F) = relabel (g.trans h) F := by
  unfold relabel; rw [map_map]; congr 1; apply Function.Embedding.ext; intro s; simp [map_map]

theorem matches_trans {n F G H} (a : isCopy n F G) (b : isCopy n G H) : isCopy n F H := by
  obtain ⟨g,hg,rfl⟩ := a
  obtain ⟨k,hk,rfl⟩ := b
  exact ⟨g.trans k,fun i hi => by simp [hg i hi,hk i hi],(relabel_comp ..).symm⟩

theorem relabel_delete (g : Equiv.Perm ℕ) (F : Family) (x : ℕ) :
    deleteAt (relabel g F) (g x) = relabel g (deleteAt F x) := by
  unfold deleteAt relabel
  rw [filter_map]
  congr 1
  ext t
  simp [Function.comp_def]

theorem range_preserved {n : ℕ} {g : Equiv.Perm ℕ} (hg : fixes n g) :
    (range n).map g.toEmbedding = range n := by
  ext y
  simp only [mem_map,mem_range,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_contra! out
    have eq := g.injective (hg (g x) out)
    omega
  · intro hy
    refine ⟨g.symm y,?_,g.apply_symm_apply _⟩
    by_contra! out
    have eq := hg (g.symm y) out
    rw [g.apply_symm_apply] at eq; omega

theorem relabel_valid {n F} (h : Valid (range n) F) {g : Equiv.Perm ℕ} (hg : fixes n g) :
    Valid (range n) (relabel g F) := by
  have stable := range_preserved hg
  constructor
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_map.mp ht
    exact ⟨stable ▸ map_subset_map.mpr (h.1 p hp).1,by simpa using (h.1 p hp).2⟩
  · intro K sub sz full
    have rev : (range n).map g.symm.toEmbedding = range n := by
      simpa [map_map] using congrArg (fun t => t.map g.symm.toEmbedding) stable.symm
    apply h.2 (K.map g.symm.toEmbedding) (rev ▸ map_subset_map.mpr sub) (by simpa using sz)
    intro t ht
    rw [powersetCard_map] at ht
    obtain ⟨p,hp,rfl⟩ := mem_map.mp ht
    obtain ⟨t,ht,eq⟩ := mem_map.mp (full hp)
    change g.finsetCongr t = p at eq
    simpa [←eq,map_map] using ht

def swaps : List (ℕ × ℕ) → Equiv.Perm ℕ
  | [] => Equiv.refl _
  | (a,b)::l => (Equiv.swap a b).trans (swaps l)
theorem swaps_fix (n : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ p∈l, p.1<n ∧ p.2<n) : fixes n (swaps l) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    have hp := hl (a,b) (by simp)
    intro i hi
    have na : i ≠ a := by omega
    have nb : i ≠ b := by omega
    simpa [swaps,Equiv.swap_apply_of_ne_of_ne na nb] using ih (fun p hp => hl p (by simp [hp])) i hi

def Classified (n m : ℕ) (templates : List Family) :=
  ∀ F : Family, Valid (range n) F → F.card=m → ∃ T∈templates, isCopy n F T

theorem lift_class {n b m : ℕ} {old new : List Family}
    (prior : Classified n b old) (upper : Bound ℕ n b)
    (avg : (n+1)*(b-1) < m*((n+1)-3)) (pos : 0<b)
    (test : ∀ (T : Family), T∈old → ∀ F : Family, Valid (range (n+1)) F → F.card=m →
      deleteAt F n = T → ∃ T'∈new, isCopy (n+1) F T') : Classified (n+1) m new := by
  intro F h size
  obtain ⟨x,hx,many⟩ := heavy_vertex (b:=b-1) h (by simpa [size] using avg)
  let s := Equiv.swap x n
  have hs : fixes (n+1) s := swaps_fix (n+1) [(x,n)] (by simpa using mem_range.mp hx)
  let R := relabel s F
  have hr := relabel_valid h hs
  have hsx : s x=n := Equiv.swap_apply_left _ _
  have cut : deleteAt R n = relabel s (deleteAt F x) := hsx ▸ relabel_delete s F x
  have cutvalid : Valid (range n) (deleteAt R n) := by
    simpa [range_add_one] using omit_valid hr n
  have le := upper _ _ (card_range n) cutvalid
  have eq : (deleteAt R n).card=b := by rw [cut] at le ⊢; simp [relabel] at le ⊢; omega
  obtain ⟨T,hT,g,hg,cg⟩ := prior _ cutvalid eq
  let A := relabel g R
  have hg' : fixes (n+1) g := fun i hi => hg i (by omega)
  have valid := relabel_valid hr hg'
  have cutA : deleteAt A n=T := by
    have z := relabel_delete g R n
    rwa [hg n le_rfl,cg] at z
  obtain ⟨T',hT',matchA⟩ := test T hT A valid (by simp [A,R,relabel,size]) cutA
  exact ⟨T',hT', matches_trans ⟨s,hs,rfl⟩ (matches_trans ⟨g,hg',rfl⟩ matchA)⟩
end Tetrahedron

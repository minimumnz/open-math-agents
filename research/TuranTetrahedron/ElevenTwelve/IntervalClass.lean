import ExactTen
import BoundedCover
/-! Vertices attaining either of two adjacent deletion sizes can be normalized by a common permutation. -/
namespace Tetrahedron
open Finset
theorem lift_interval {n low high m : ℕ} {old new : List Family}
    (prior : ∀ F : Family, Valid (range n) F → low ≤ F.card → F.card ≤ high →
      ∃ T∈old, isCopy n F T) (upper : Bound ℕ n high)
    (avg : (n+1)*(low-1) < m*((n+1)-3)) (pos : 0<low)
    (test : ∀ (T : Family), T∈old → ∀ F : Family, Valid (range (n+1)) F → F.card=m →
      deleteAt F n = T → ∃ T'∈new, isCopy (n+1) F T') : Classified (n+1) m new := by
  intro F h size
  obtain ⟨x,hx,many⟩ := heavy_vertex (b:=low-1) h (by simpa [size] using avg)
  let s := Equiv.swap x n
  have hs : fixes (n+1) s := swaps_fix (n+1) [(x,n)] (by simpa using mem_range.mp hx)
  let R := relabel s F
  have hr := relabel_valid h hs
  have hsx : s x=n := Equiv.swap_apply_left _ _
  have cut : deleteAt R n = relabel s (deleteAt F x) := hsx ▸ relabel_delete s F x
  have cutvalid : Valid (range n) (deleteAt R n) := by
    simpa [range_add_one] using omit_valid hr n
  have lb : low ≤ (deleteAt R n).card := by rw [cut]; simp [relabel]; omega
  obtain ⟨T,hT,g,hg,cg⟩ := prior _ cutvalid lb (upper _ _ (card_range n) cutvalid)
  let A := relabel g R
  have hg' : fixes (n+1) g := fun i hi => hg i (by omega)
  have valid := relabel_valid hr hg'
  have cutA : deleteAt A n=T := by
    have z := relabel_delete g R n
    rwa [hg n le_rfl,cg] at z
  obtain ⟨T',hT',matchA⟩ := test T hT A valid (by simp [A,R,relabel,size]) cutA
  exact ⟨T',hT', matches_trans ⟨s,hs,rfl⟩ (matches_trans ⟨g,hg',rfl⟩ matchA)⟩

def pairCodes (n : ℕ) := (pairsAt n).image code

theorem extension_on {n count budget oldCount : ℕ} {B F : Family}
    (h : Valid (range (n+1)) F) (size : F.card=count) (base : deleteAt F n=B)
    (bsize : B.card=oldCount) (ar : oldCount+n.choose 2=budget+count)
    {cs : List CoverProof.Clause} {good : List (Finset ℕ)}
    (checked : ∀ M : Finset ℕ, M.card=budget → M⊆pairCodes n → CoverProof.Hits M cs → M∈good)
    (face : ∀ c∈cs, ∃ t∈B, ∀ p∈t.powersetCard 2, code p∈c)
    {targets : List Family} {rows : Rows} (eq : good=rows.map Prod.fst)
    (renames : tableValid (n+1) (addLink n B) targets rows) :
    ∃ T∈targets, isCopy (n+1) F T := by
  have z := link_size h
  rw [size,base,bsize,ar] at z
  have sub : linkMask n F ⊆ pairCodes n :=
    image_subset_image (filter_subset _ _)
  obtain ⟨T,hT,equiv⟩ := read_table renames (eq ▸ checked (linkMask n F) (by omega) sub (link_hits h _ (base ▸ face)))
  have part := link_partition h
  rw [base] at part
  exact ⟨T,hT,part ▸ equiv⟩
end Tetrahedron

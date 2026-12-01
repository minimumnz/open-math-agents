import RainbowOrientation
import RainbowLoss

namespace Tetrahedron.Orientation
open Finset
variable {U : Type*} [Fintype U] [DecidableEq U]

def fibre (i : Fin 3) : Finset (Fin 3 × U) := univ.map (inClass i)

private theorem fibres_disjoint {i j : Fin 3} (diff : i≠j) : Disjoint (fibre (U:=U) i) (fibre j) := by
  apply disjoint_left.mpr
  intro t ht ht'
  obtain ⟨x,_,rfl⟩ := mem_map.mp ht
  obtain ⟨y,_,h⟩ := mem_map.mp ht'
  exact diff (congrArg Prod.fst h).symm

/-- When each pair has more outside neighbours than one plus the rainbow
loss, its present extensions choose at most one of the two outside colours. -/
theorem unique_of_link_sizes (H : Finset (Finset (Fin 3 × U))) (free : Free H)
    (dense : ∀ (i j l : Fin 3), i≠j → i≠l → j≠l → ∀ p : Finset U, p.card=2 →
      (∑ q∈fibre j ×ˢ fibre l, (MixedDeficit.holes H (fibre i) q).card) + 1 <
        (MixedDeficit.neighbors H (p.map (inClass i)) (fibre j)).card +
        (MixedDeficit.neighbors H (p.map (inClass i)) (fibre l)).card)
    {i j l : Fin 3} {p : Finset U} (hp : p.card=2)
    (one : outside H i p j) (two : outside H i p l) : j=l := by
  classical
  by_contra jl
  obtain ⟨ji,x,hx⟩ := one
  obtain ⟨li,y,hy⟩ := two
  have pair : p.map (inClass i) ∈ (fibre i).powersetCard 2 := by
    exact mem_powersetCard.mpr ⟨map_subset_map.mpr (subset_univ _),by simpa using hp⟩
  have split := MixedDeficit.unsplit_of_large_link H (fibre i) (fibre j) (fibre l)
    (fibres_disjoint ji.symm) (fibres_disjoint li.symm) (fibres_disjoint jl) free pair
    (dense i j l ji.symm li.symm jl p hp)
  have mem (t : Fin 3) (v : U) (h : mixedEdge i p t v ∈ H) :
      (t,v) ∈ MixedDeficit.neighbors H (p.map (inClass i)) (fibre t) :=
    mem_filter.mpr ⟨mem_map.mpr ⟨v,mem_univ _,rfl⟩,h⟩
  rcases split with e|e
  · exact (ne_empty_of_mem (mem j x hx)) e
  · exact (ne_empty_of_mem (mem l y hy)) e

/-- Adding a triple in the reverse direction through p costs at least
|B| deletions from the original forward link of p and the rainbow triples. -/
theorem reversal_cost (H : Finset (Finset (Fin 3 × U))) (free : Free H)
    {i j l : Fin 3} (ij : i≠j) (il : i≠l) (jl : j≠l)
    {p : Finset U} (hp : p.card=2) (rev : outside H i p l) :
    Fintype.card U ≤
      ((fibre (U:=U) j).card - (MixedDeficit.neighbors H (p.map (inClass i)) (fibre j)).card) +
      ∑ q∈fibre j ×ˢ fibre l, (MixedDeficit.holes H (fibre i) q).card := by
  classical
  have pair : p.map (inClass i) ∈ (fibre i).powersetCard 2 :=
    mem_powersetCard.mpr ⟨map_subset_map.mpr (subset_univ _),by simpa using hp⟩
  have rect := MixedDeficit.pair_rectangle H (fibre i) (fibre j) (fibre l)
    (fibres_disjoint ij) (fibres_disjoint il) (fibres_disjoint jl) free pair
  obtain ⟨_,x,hx⟩ := rev
  have mem : (l,x) ∈ MixedDeficit.neighbors H (p.map (inClass i)) (fibre l) :=
    mem_filter.mpr ⟨mem_map.mpr ⟨x,mem_univ _,rfl⟩,hx⟩
  have pos := card_pos.mpr (show (MixedDeficit.neighbors H (p.map (inClass i)) (fibre l)).Nonempty from ⟨_,mem⟩)
  have cost := (Nat.le_mul_of_pos_right _ pos).trans rect
  have size : (fibre (U:=U) j).card = Fintype.card U := by simp [fibre]
  omega

/-- A monochrome triple requires a deleted forward face for every vertex
in the successor class, counted separately by its outside vertex. -/
theorem mono_cost (H : Finset (Finset (Fin 3 × U))) (free : Free H)
    {i j : Fin 3} (ij : i≠j) {t : Finset U} (ht : t.card=3) (present : t.map (inClass i) ∈ H) :
    Fintype.card U ≤ ∑ x : U, ((t.powersetCard 2).filter
        (fun p => mixedEdge i p j x ∉ H)).card := by
  classical
  have charge (x : U) : 1 ≤ ((t.powersetCard 2).filter (fun p => mixedEdge i p j x ∉ H)).card := by
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp ht
    apply card_pos.mpr
    by_contra! empty
    have live (p : Finset U) (pair : p ∈ ({a,b,c} : Finset U).powersetCard 2) : mixedEdge i p j x ∈ H := by
      by_contra h
      exact (ne_empty_of_mem (mem_filter.mpr ⟨pair,h⟩)) empty
    have m := MixedDeficit.missing_rainbow H free (a := (i,a)) (b := (i,b)) (y := (i,c)) (z := (j,x))
      (by simp [ab]) (by simp [ac]) (by simp [ij]) (by simp [bc]) (by simp [ij]) (by simp [ij])
      (by convert present using 1 <;> ext v <;> simp <;> tauto)
      (by simpa [mixedEdge] using live {a,b} (by simp [insert_subset_iff,ab]))
    rcases m with m|m
    · exact m (by convert live {a,c} (by simp [insert_subset_iff,ac]) using 1 <;> ext v <;> simp [mixedEdge] <;> tauto)
    · exact m (by convert live {b,c} (by simp [insert_subset_iff,bc]) using 1 <;> ext v <;> simp [mixedEdge] <;> tauto)
  simpa using sum_le_sum (s := (univ : Finset U)) (fun x _ => charge x)

#print axioms mono_cost
#print axioms reversal_cost
#print axioms unique_of_link_sizes
end Tetrahedron.Orientation

import FourteenCriterion

namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]

/-- Double deletions from a sixteen-vertex family measure exactly the deficit of each deletion. -/
theorem sixteen_row {S : Finset V} {F : Finset (Finset V)} (h : Valid S F)
    (sz : S.card=16) (b : Bound V 14 220) {x : V} (hx : x∈S) :
    ∑ y ∈ S.erase x, (220-(deleteAt (deleteAt F x) y).card) =
      12*(275-(deleteAt F x).card) := by
  have sx : (S.erase x).card=15 := by rw [card_erase_of_mem hx,sz]
  have up : ∀ y ∈ S.erase x, (deleteAt (deleteAt F x) y).card ≤ 220 := by
    intro y hy
    exact b _ _ (by rw [card_erase_of_mem hy,sx]) (omit_valid (omit_valid h x) y)
  rw [sum_tsub_distrib _ up,omit_sum (omit_valid h x)]
  simp [sx]
  omega

theorem double_delete_good {S : Finset V} {F : Finset (Finset V)} (h : Valid S F)
    (sz : S.card=16) (b : Bound V 14 220) {x y : V} (hx : x∈S) (hy : y∈S.erase x)
    (good : (deleteAt F x).card=275) : (deleteAt (deleteAt F x) y).card=220 := by
  have row := sixteen_row h sz b hx
  rw [good] at row
  have z := single_le_sum (s:=S.erase x) (f:=fun u => 220-(deleteAt (deleteAt F x) u).card)
    (fun _ _ => Nat.zero_le _) hy
  have up := b _ _ (by rw [card_erase_of_mem hy,card_erase_of_mem hx,sz]) (omit_valid (omit_valid h x) y)
  omega

theorem many_good_deletions {S : Finset V} {F : Finset (Finset V)} (h : Valid S F)
    (sz : S.card=16) (edges : F.card=338) (b : Bound V 15 275) :
    10 ≤ (S.filter (fun x => (deleteAt F x).card=275)).card := by
  let bad := fun x => (deleteAt F x).card ≠ 275
  have up : ∀ x∈S, (deleteAt F x).card ≤ 275 := fun x hx =>
    b _ _ (by rw [card_erase_of_mem hx,sz]) (omit_valid h x)
  have total : ∑ x∈S, (275-(deleteAt F x).card) = 6 := by
    rw [sum_tsub_distrib _ up,omit_sum h,sz,edges]
    simp [sz]
  have cost : (S.filter bad).card ≤ ∑ x∈S, (275-(deleteAt F x).card) := by
    calc
      _ = ∑ _x ∈ S.filter bad, 1 := by simp
      _ ≤ ∑ x ∈ S.filter bad, (275-(deleteAt F x).card) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨mem,ne⟩ := mem_filter.mp hx
        change (deleteAt F x).card ≠ 275 at ne
        specialize up x mem
        omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have partition := card_filter_add_card_filter_not (s:=S) (fun x => (deleteAt F x).card=275)
  change _ + (S.filter bad).card = _ at partition
  omega
#print axioms many_good_deletions
#print axioms double_delete_good

/-- If a 336-edge family avoids both dense fifteen-vertex strata, every deletion has 273 edges. -/
theorem sixteen_regular_remainder {S : Finset V} {F : Finset (Finset V)} (h : Valid S F)
    (sz : S.card=16) (edges : F.card=336) (up : ∀ y∈S, (deleteAt F y).card≤273)
    {x : V} (hx : x∈S) : (deleteAt F x).card=273 := by
  have total : ∑ y∈S, (273-(deleteAt F y).card) = 0 := by
    rw [sum_tsub_distrib _ up,omit_sum h,sz,edges]
    simp [sz]
  have z := single_le_sum (s:=S) (f:=fun y => 273-(deleteAt F y).card)
    (fun _ _ => Nat.zero_le _) hx
  have ux := up x hx
  omega
#print axioms sixteen_regular_remainder
end Tetrahedron

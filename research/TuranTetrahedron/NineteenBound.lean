import DeletionMultiplicity

namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]

/-- Two levels of deletion improve the single averaging bound 577 to 576. -/
theorem nineteen_from_seventeen (upper : Bound V 17 405) : Bound V 19 576 := by
  intro S F size h
  have b18 := eighteen_from_seventeen upper
  have crude : F.card ≤ 577 := delete_bound b18 (by decide) S F size h
  by_contra! larger
  have edges : F.card=577 := by omega
  let D := fun x => 486-(deleteAt F x).card
  let E := fun x y => 405-(deleteAt (deleteAt F x) y).card
  have up (x) (hx : x∈S) : (deleteAt F x).card ≤ 486 :=
    b18 _ _ (by rw [card_erase_of_mem hx,size]) (omit_valid h x)
  have total : ∑ x∈S, D x = 2 := by
    unfold D
    rw [sum_tsub_distrib _ up,omit_sum h,size,edges]
    simp [size]
  have small (x) (hx : x∈S) : D x ≤ 2 := total ▸ single_le_sum (fun _ _ => Nat.zero_le _) hx
  have row (x) (hx : x∈S) : ∑ y∈S.erase x, E x y = 15*D x := by
    have sx : (S.erase x).card=18 := by rw [card_erase_of_mem hx,size]
    have up2 (y) (hy : y∈S.erase x) : (deleteAt (deleteAt F x) y).card ≤ 405 :=
      upper _ _ (by rw [card_erase_of_mem hy,sx]) (omit_valid (omit_valid h x) y)
    unfold E D
    rw [sum_tsub_distrib _ up2,omit_sum (omit_valid h x)]
    simp [sx]
    omega
  have zero (x) (hx : x∈S) : D x = 0 := by
    have each (y) (hy : y∈S.erase x) : E x y ≤ 14*D y := by
      have ys := mem_of_mem_erase hy
      by_cases dy : D y=0
      · have swap : E x y = E y x := by simp [E,omit_comm F x y]
        have mem : x∈S.erase y := mem_erase.mpr ⟨(ne_of_mem_erase hy).symm,hx⟩
        have le := single_le_sum (s:=S.erase y) (f:=E y) (fun _ _ => Nat.zero_le _) mem
        rw [row y ys,dy] at le
        omega
      · have sx := small x hx
        have sy := small y ys
        have inc := pair_delete_count F x y
        rw [edges] at inc
        unfold D at sx sy dy ⊢
        unfold E
        omega
    have sum := sum_le_sum each
    rw [row x hx,←mul_sum] at sum
    have rest : ∑ y∈S.erase x, D y + D x = 2 := by rw [sum_erase_add _ _ hx,total]
    omega
  rw [sum_eq_zero zero] at total
  contradiction

theorem nineteen_witness :
    Valid univ (balancedFamily 19) ∧ (balancedFamily 19).card = 573 := by
  set_option maxHeartbeats 0 in
  set_option maxRecDepth 500000 in
  exact ⟨cyclic_valid _, by decide +kernel⟩

theorem density_from_seventeen (upper : Bound V 17 405) {n : ℕ} (hn : 19 ≤ n) :
    Bound V n (192*n.choose 3/323) :=
  propagate_density (s:=19) (by decide) (by decide) (nineteen_from_seventeen upper) hn

theorem nineteen_needs_full_parent {S : Finset V} {F : Finset (Finset V)}
    (h : Valid S F) (size : S.card=19) (edges : F.card=576) (upper : Bound V 17 405) :
    ∃ x∈S, (deleteAt F x).card=486 := by
  have m := deletion_multiplicity h (a:=486) (fun x hx =>
    eighteen_from_seventeen upper _ _ (by rw [card_erase_of_mem hx,size]) (omit_valid h x))
  rw [size,edges] at m
  have pos : 0 < (S.filter (fun x => (deleteAt F x).card=486)).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  exact ⟨x,mem_filter.mp hx⟩

#print axioms nineteen_needs_full_parent
#print axioms nineteen_witness
#print axioms density_from_seventeen
#print axioms nineteen_from_seventeen
end Tetrahedron

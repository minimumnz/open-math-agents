import Density

/-! A second vertex deletion turns deficits into weighted degrees of a loopless graph. -/
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]
def deleteAt (F : Finset (Finset V)) (x : V) := F.filter (fun e => x ∉ e)

theorem omit_valid {S : Finset V} {F : Finset (Finset V)} (h : Valid S F) (x : V) :
    Valid (S.erase x) (deleteAt F x) := by
  constructor
  · intro e he
    obtain ⟨he,absent⟩ := mem_filter.mp he
    exact ⟨fun y hy => mem_erase.mpr ⟨fun eq => absent (eq ▸ hy),(h.1 e he).1 hy⟩,(h.1 e he).2⟩
  · intro K sub sz full
    exact h.2 K (sub.trans (erase_subset _ _)) sz (fun t ht => (mem_filter.mp (full ht)).1)

theorem omit_comm (F : Finset (Finset V)) (x y : V) : deleteAt (deleteAt F x) y = deleteAt (deleteAt F y) x := by
  ext; simp [deleteAt]; tauto

theorem omit_sum {S : Finset V} {F : Finset (Finset V)} (h : Valid S F) :
    ∑ x ∈ S, (deleteAt F x).card = F.card * (S.card-3) := by
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=F) (t:=S)
    (fun (e : Finset V) (x : V) => x ∉ e)
  change _ = ∑ x ∈ S, (deleteAt F x).card at count
  rw [←count]
  calc
    _ = ∑ _e ∈ F, (S.card-3) := by
      apply sum_congr rfl; intro e he
      have eq : S.bipartiteAbove (fun (t : Finset V) (x : V) => x ∉ t) e = S \ e := by ext; simp
      rw [eq,card_sdiff_of_subset (h.1 e he).1,(h.1 e he).2]
    _ = _ := by simp

theorem row_deficit {S : Finset V} {F : Finset (Finset V)} (h : Valid S F) (sz : S.card=10)
    {x : V} (hx : x ∈ S) :
    ∑ y ∈ S.erase x, (36-(deleteAt (deleteAt F x) y).card) = 6*(54-(deleteAt F x).card) := by
  have sx : (S.erase x).card=9 := by rw [card_erase_of_mem hx,sz]
  have upper : ∀ y ∈ S.erase x, (deleteAt (deleteAt F x) y).card ≤ 36 := by
    intro y hy
    exact eight_bound _ _ (by rw [card_erase_of_mem hy,sx]) (omit_valid (omit_valid h x) y)
  rw [sum_tsub_distrib _ upper,omit_sum (omit_valid h x)]
  simp [sx]
  omega

theorem total_deficit {S : Finset V} {F : Finset (Finset V)} (h : Valid S F) (sz : S.card=10) :
    ∑ x ∈ S, (54-(deleteAt F x).card) = 540-7*F.card := by
  have upper : ∀ x ∈ S, (deleteAt F x).card ≤ 54 := by
    intro x hx; exact nine_bound _ _ (by rw [card_erase_of_mem hx,sz]) (omit_valid h x)
  rw [sum_tsub_distrib _ upper,omit_sum h]; simp [sz,Nat.mul_comm]

theorem deficit_twice_le {S : Finset V} {F : Finset (Finset V)} (h : Valid S F) (sz : S.card=10)
    {x : V} (hx : x∈S) : 2*(54-(deleteAt F x).card) ≤ 540-7*F.card := by
  let D := fun y => 54-(deleteAt F y).card
  let E := fun y z => 36-(deleteAt (deleteAt F y) z).card
  have R (y) (hy : y∈S) : ∑ z ∈ S.erase y, E y z = 6*D y := row_deficit h sz hy
  have L : ∑ y ∈ S.erase x, E x y ≤ ∑ y ∈ S.erase x, 6*D y := by
    apply sum_le_sum
    intro y hy
    rw [←R y (mem_of_mem_erase hy)]
    have mem : x ∈ S.erase y := mem_erase.mpr ⟨(ne_of_mem_erase hy).symm,hx⟩
    have swap : E x y = E y x := by simp [E,omit_comm F x y]
    rw [swap]
    exact single_le_sum (fun _ _ => Nat.zero_le _) mem
  rw [R x hx,←mul_sum] at L
  have total : ∑ y ∈ S.erase x, D y + D x = 540-7*F.card := by
    rw [sum_erase_add _ _ hx]; exact total_deficit h sz
  change 2*D x ≤ _
  omega

theorem ten_bound : Bound V 10 76 := by
  intro S F sz h
  have init : F.card ≤ 77 := delete_bound nine_bound (by decide) S F sz h
  by_contra! large
  have eq : F.card = 77 := by omega
  have zero (x) (hx : x∈S) : 54-(deleteAt F x).card = 0 := by
    have := deficit_twice_le h sz hx
    rw [eq] at this; omega
  have bad := total_deficit h sz
  rw [sum_eq_zero zero,eq] at bad
  contradiction
theorem ten_density {n : ℕ} (hn : 10 ≤ n) : Bound V n (19*n.choose 3/30) :=
  propagate_density (s:=10) (by decide) (by decide) ten_bound hn
#print axioms ten_bound
#print axioms ten_density
end Tetrahedron

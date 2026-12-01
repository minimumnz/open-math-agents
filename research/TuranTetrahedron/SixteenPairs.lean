import SixteenDeficits

namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]
def pairDegree (F : Finset (Finset V)) (x y : V) :=
  (F.filter (fun e => x∈e ∧ y∈e)).card

theorem pair_delete_count (F : Finset (Finset V)) (x y : V) :
    F.card + (deleteAt (deleteAt F x) y).card =
      (deleteAt F x).card + (deleteAt F y).card + pairDegree F x y := by
  let A := deleteAt F x
  let B := deleteAt F y
  have cap : A ∩ B = deleteAt (deleteAt F x) y := by ext; simp [A,B,deleteAt]; tauto
  have cup : A ∪ B = F.filter (fun e => ¬(x∈e ∧ y∈e)) := by ext; simp [A,B,deleteAt]; tauto
  have u := card_union_add_card_inter A B
  rw [cup,cap] at u
  have p := card_filter_add_card_filter_not (s:=F) (fun e => x∈e ∧ y∈e)
  change _ + _ = A.card + B.card + (F.filter (fun e => x∈e ∧ y∈e)).card
  omega

theorem regular_pair_range {S : Finset V} {F : Finset (Finset V)} (h : Valid S F)
    (sz : S.card=16) (edges : F.card=336)
    (reg : ∀ x∈S, (deleteAt F x).card=273) (upper : Bound V 14 220)
    {x : V} (hx : x∈S) :
    (∀ y∈S.erase x, pairDegree F x y ≤ 10) ∧ ∃ y∈S.erase x, 9 ≤ pairDegree F x y := by
  have one : (S.erase x).card=15 := by rw [card_erase_of_mem hx,sz]
  have eqn (y) (hy : y∈S.erase x) := pair_delete_count F x y
  constructor
  · intro y hy
    have p := eqn y hy
    rw [edges,reg x hx,reg y (mem_of_mem_erase hy)] at p
    have b := upper _ _ (by rw [card_erase_of_mem hy,one]) (omit_valid (omit_valid h x) y)
    omega
  · obtain ⟨y,hy,heavy⟩ := heavy_vertex (b:=218) (omit_valid h x)
      (by rw [one,reg x hx]; decide)
    have p := eqn y hy
    rw [edges,reg x hx,reg y (mem_of_mem_erase hy)] at p
    exact ⟨y,hy,by omega⟩
#print axioms regular_pair_range
end Tetrahedron

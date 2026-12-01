import NineteenBound
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]

theorem three_deletion_inequality (F : Finset (Finset V)) (x y z : V) :
    (deleteAt F x).card + (deleteAt F y).card + (deleteAt F z).card +
      (deleteAt (deleteAt (deleteAt F x) y) z).card ≤
    F.card + (deleteAt (deleteAt F x) y).card + (deleteAt (deleteAt F x) z).card +
      (deleteAt (deleteAt F y) z).card := by
  have sub : pairDegree (deleteAt F x) y z ≤ pairDegree F y z := by
    apply card_le_card
    intro t ht
    obtain ⟨old,hy,hz⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(mem_filter.mp old).1,hy,hz⟩
  have one := pair_delete_count F y z
  have two := pair_delete_count (deleteAt F x) y z
  omega

theorem eighteen_regular_deletion {S : Finset V} {F : Finset (Finset V)}
    (valid : Valid S F) (size : S.card=18) (edges : F.card=486) (up : Bound V 17 405)
    {x : V} (hx : x∈S) : (deleteAt F x).card=405 := by
  have cap (y) (hy : y∈S) : (deleteAt F y).card≤405 :=
    up _ _ (by rw [card_erase_of_mem hy,size]) (omit_valid valid y)
  have sum : ∑ y∈S,(405-(deleteAt F y).card)=0 := by
    rw [sum_tsub_distrib _ cap,omit_sum valid]
    simp [size,edges]
  have le := single_le_sum (s:=S) (f:=fun y => 405-(deleteAt F y).card) (fun _ _ => Nat.zero_le _) hx
  have ux := cap x hx
  omega

/-- A 275-triple core on fifteen vertices in an extremal eighteen-vertex
family extends to a largest sixteen-vertex family using a restored vertex. -/
theorem eighteen_dense_pair {S : Finset V} {F : Finset (Finset V)}
    (valid : Valid S F) (size : S.card=18) (edges : F.card=486) (up : Bound V 17 405)
    (b16 : Bound V 16 335) {x y z : V} (hx : x∈S) (hy : y∈S.erase x)
    (hz : z∈(S.erase x).erase y) (core : (deleteAt (deleteAt (deleteAt F x) y) z).card=275) :
    (deleteAt (deleteAt F x) y).card=335 ∨ (deleteAt (deleteAt F x) z).card=335 ∨
    (deleteAt (deleteAt F y) z).card=335 := by
  have xz := mem_of_mem_erase hz
  have yS := mem_of_mem_erase hy
  have yz : z∈S.erase y := mem_erase.mpr ⟨ne_of_mem_erase hz,mem_of_mem_erase xz⟩
  have cap (a b) (ha : a∈S) (hb : b∈S.erase a) : (deleteAt (deleteAt F a) b).card≤335 :=
    b16 _ _ (by rw [card_erase_of_mem hb,card_erase_of_mem ha,size]) (omit_valid (omit_valid valid a) b)
  have q := three_deletion_inequality F x y z
  rw [eighteen_regular_deletion valid size edges up hx,eighteen_regular_deletion valid size edges up yS,
    eighteen_regular_deletion valid size edges up (mem_of_mem_erase xz),core,edges] at q
  have := cap x y hx hy
  have := cap x z hx xz
  have := cap y z yS yz
  omega

#print axioms eighteen_dense_pair
end Tetrahedron

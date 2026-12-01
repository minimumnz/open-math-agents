import DenseEighteen
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]

theorem pair_degree_erase_eq {S : Finset V} {F : Finset (Finset V)} (valid : Valid S F)
    {x y z : V} (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    pairDegree (deleteAt F x) y z + (if {x,y,z}∈F then 1 else 0) = pairDegree F y z := by
  classical
  let P := F.filter (fun e => y∈e ∧ z∈e)
  have one : P.filter (fun e => x∈e) = if {x,y,z}∈F then {{x,y,z}} else ∅ := by
    have unique (e) (he : e∈P.filter (fun e => x∈e)) : e={x,y,z} := by
      obtain ⟨hp,xe⟩ := mem_filter.mp he
      obtain ⟨hf,ye,ze⟩ := mem_filter.mp hp
      have sub : {x,y,z} ⊆ e := by simp [insert_subset_iff,xe,ye,ze]
      exact (eq_of_subset_of_card_le sub (by rw [(valid.1 e hf).2]; simp [xy,xz,yz])).symm
    split_ifs with h
    · ext e
      constructor
      · intro he; exact mem_singleton.mpr (unique e he)
      · intro he
        rw [mem_singleton.mp he]
        simp [P,h]
    · apply eq_empty_iff_forall_notMem.mpr
      intro e he
      exact h (unique e he ▸ (mem_filter.mp (mem_filter.mp he).1).1)
  have rest : P.filter (fun e => x∉e) = (deleteAt F x).filter (fun e => y∈e ∧ z∈e) := by
    ext e; simp [P,deleteAt]; tauto
  have count := card_filter_add_card_filter_not (s:=P) (fun e => x∈e)
  rw [one,rest] at count
  unfold pairDegree
  change _ = P.card
  split_ifs at count ⊢ <;> simp_all [Nat.add_comm]

theorem eighteen_three_codegrees {S : Finset V} {F : Finset (Finset V)} (valid : Valid S F)
    (size : S.card=18) (edges : F.card=486) (up : Bound V 17 405)
    {x y z : V} (hx : x∈S) (hy : y∈S) (hz : z∈S) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    (deleteAt (deleteAt (deleteAt F x) y) z).card + (if {x,y,z}∈F then 1 else 0) =
      243 + pairDegree F x y + pairDegree F x z + pairDegree F y z := by
  have a := pair_delete_count F x y
  have b := pair_delete_count F x z
  have c := pair_delete_count (deleteAt F x) y z
  have f := pair_degree_erase_eq valid xy xz yz
  have dx := eighteen_regular_deletion valid size edges up hx
  have dy := eighteen_regular_deletion valid size edges up hy
  have dz := eighteen_regular_deletion valid size edges up hz
  omega

/-- When every fifteen-vertex core has at most 273 triples, two
codegree-eleven pairs sharing a vertex have a closing pair of codegree at
most nine. Equality forces their three vertices to form a triple. -/
theorem eighteen_high_pair_path {S : Finset V} {F : Finset (Finset V)} (valid : Valid S F)
    (size : S.card=18) (edges : F.card=486) (up : Bound V 17 405)
    {x y z : V} (hx : x∈S) (hy : y∈S) (hz : z∈S) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (small : (deleteAt (deleteAt (deleteAt F x) y) z).card≤273)
    (one : pairDegree F x y=11) (two : pairDegree F x z=11) :
    pairDegree F y z≤9 ∧ (pairDegree F y z=9 → {x,y,z}∈F) := by
  have eq := eighteen_three_codegrees valid size edges up hx hy hz xy xz yz
  by_cases mem : {x,y,z}∈F <;> simp [mem,one,two] at eq ⊢ <;> omega

#print axioms eighteen_high_pair_path
#print axioms eighteen_three_codegrees
end Tetrahedron

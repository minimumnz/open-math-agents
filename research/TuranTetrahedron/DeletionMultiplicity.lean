import SixteenConsequences

namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {F : Finset (Finset V)}

/-- Count how many single-vertex deletions must attain a common upper bound. -/
theorem deletion_multiplicity {a : ℕ} (h : Valid S F)
    (up : ∀ x∈S, (deleteAt F x).card ≤ a) :
    S.card - (S.card*a - F.card*(S.card-3)) ≤
      (S.filter (fun x => (deleteAt F x).card=a)).card := by
  let bad := fun x => (deleteAt F x).card ≠ a
  have total : ∑ x∈S, (a-(deleteAt F x).card) = S.card*a - F.card*(S.card-3) := by
    rw [sum_tsub_distrib _ up,omit_sum h]
    simp
  have cost : (S.filter bad).card ≤ ∑ x∈S, (a-(deleteAt F x).card) := by
    calc
      _ = ∑ _x ∈ S.filter bad, 1 := by simp
      _ ≤ ∑ x ∈ S.filter bad, (a-(deleteAt F x).card) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨mem,ne⟩ := mem_filter.mp hx
        change (deleteAt F x).card ≠ a at ne
        specialize up x mem
        omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have part := card_filter_add_card_filter_not (s:=S) (fun x => (deleteAt F x).card=a)
  change _ + (S.filter bad).card = _ at part
  omega

theorem seventeen_six_parents (h : Valid S F) (size : S.card=17) (edges : F.card=406)
    (upper : Bound V 16 335) : 6 ≤ (S.filter (fun x => (deleteAt F x).card=335)).card := by
  have z := deletion_multiplicity h (a:=335) (fun x hx =>
    upper _ _ (by rw [card_erase_of_mem hx,size]) (omit_valid h x))
  simpa [size,edges] using z

theorem eighteen_fifteen_parents (h : Valid S F) (size : S.card=18) (edges : F.card=487)
    (upper : Bound V 16 335) : 15 ≤ (S.filter (fun x => (deleteAt F x).card=406)).card := by
  have z := deletion_multiplicity h (a:=406) (fun x hx =>
    seventeen_from_sixteen upper _ _ (by rw [card_erase_of_mem hx,size]) (omit_valid h x))
  simpa [size,edges] using z

theorem seventeen_sparse_parent_multiplicity (h : Valid S F) (size : S.card=17)
    {x : V} (hx : x∈S) (extreme : (deleteAt F x).card=335)
    (sparse : ∀ y∈S.erase x, (deleteAt (deleteAt F x) y).card≤273) :
    3 ≤ ((S.erase x).filter (fun y => (deleteAt (deleteAt F x) y).card=273)).card := by
  have z := deletion_multiplicity (omit_valid h x) sparse
  simpa [card_erase_of_mem hx,size,extreme] using z

#print axioms deletion_multiplicity
#print axioms seventeen_six_parents
#print axioms eighteen_fifteen_parents
#print axioms seventeen_sparse_parent_multiplicity
end Tetrahedron

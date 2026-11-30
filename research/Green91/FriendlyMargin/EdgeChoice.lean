import GraphEditDistance
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Choosing an available edge while controlling all record degrees -/

namespace FriendlyGraph
open Finset
open scoped Classical

/-- If there are sufficiently many candidate edits compared with the number of
previously recorded edges, some candidate has both endpoints below the cap. -/
theorem edge_choice {n D : ℕ} (R C : SimpleGraph (Fin n))
    (slack : 2*R.edgeFinset.card*n < C.edgeFinset.card*D) :
    ∃ u v : Fin n, C.Adj u v ∧ R.degree u<D ∧ R.degree v<D := by
  classical
  let S := univ.filter fun u => D≤R.degree u
  have budget : S.card*D≤2*R.edgeFinset.card := by
    rw [←R.sum_degrees_eq_twice_card_edges]
    calc _ = ∑ _u∈S, D := by simp
         _ ≤ ∑ u∈S, R.degree u := sum_le_sum fun u hu => (mem_filter.mp hu).2
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  by_contra! h
  let E := (S ×ˢ (univ : Finset (Fin n))).image (fun p => s(p.1,p.2))
  have cover : C.edgeFinset ⊆ E := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      have ab : C.Adj a b := by simpa using he
      by_cases ha : D≤R.degree a
      · exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,mem_univ _⟩,rfl⟩
      · have hb := h a b ab (Nat.lt_of_not_ge ha)
        exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,mem_univ _⟩,Sym2.eq_swap⟩
  have cap : C.edgeFinset.card≤S.card*n := by
    apply (card_le_card cover).trans
    simpa [E] using (card_image_le (s := S ×ˢ (univ : Finset (Fin n))) (f := fun p => s(p.1,p.2)))
  exact (not_lt_of_ge (calc C.edgeFinset.card*D ≤ S.card*n*D := Nat.mul_le_mul_right _ cap
                           _ = S.card*D*n := by ring
                           _ ≤ _ := Nat.mul_le_mul_right _ budget)) slack

#print axioms edge_choice
end FriendlyGraph

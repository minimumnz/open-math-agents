import Mathlib

namespace CyclicLinkBound
open Finset
variable {V : Type*} [DecidableEq V]

/-- In a larger class A, some vertex has fewer than |A| neighbors in A and its
successor B combined, if a B-vertex cannot complete an adjacent pair in A. -/
theorem clique_deletion (G : V → V → Prop) [DecidableRel G]
    (symm : ∀ x y, G x y → G y x) (irrefl : ∀ x, ¬G x x)
    (A B : Finset V) (larger : B.card<A.card)
    (forbidden : ∀ x∈A, ∀ y∈A, G x y → ∀ b∈B, G x b → ¬G y b) :
    ∃ x∈A, (A.filter (G x)).card + (B.filter (G x)).card < A.card := by
  classical
  let clique := fun S : Finset V => ∀ x∈S, ∀ y∈S, x≠y → G x y
  let sets := A.powerset.filter clique
  have empty : ∅∈sets := by simp [sets,clique]
  obtain ⟨Q,hQ,best⟩ := sets.exists_max_image Finset.card ⟨∅,empty⟩
  obtain ⟨subset,hcl⟩ := mem_filter.mp hQ
  have sub := mem_powerset.mp subset
  have cover (a) (ha : a∈A) : ∃ q∈Q, ¬G q a := by
    by_contra! miss
    have absent : a∉Q := fun h => irrefl a (miss a h)
    have enlarged : insert a Q∈sets := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset ha sub),?_⟩
      intro x hx y hy ne
      by_cases xa : x=a
      · subst x
        have yQ := (mem_insert.mp hy).resolve_left (Ne.symm ne)
        exact symm _ _ (miss _ yQ)
      · have xQ := (mem_insert.mp hx).resolve_left xa
        by_cases ya : y=a
        · subst y
          exact miss _ xQ
        · exact hcl x xQ y ((mem_insert.mp hy).resolve_left ya) ne
    have bad := best _ enlarged
    rw [card_insert_of_notMem absent] at bad
    omega
  have lower : A.card ≤ ∑ q∈Q, (A.filter (fun a => ¬G q a)).card := by
    rw [show (∑ q∈Q, (A.filter (fun a => ¬G q a)).card) =
      ∑ a∈A, (Q.filter (fun q => ¬G q a)).card from
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun q a => ¬G q a)]
    calc
      _ = ∑ _a∈A, 1 := by simp
      _ ≤ _ := sum_le_sum (fun a ha => one_le_card.mpr (by
        obtain ⟨q,hq,hn⟩ := cover a ha
        exact ⟨q,mem_filter.mpr ⟨hq,hn⟩⟩))
  have upper : ∑ q∈Q, (B.filter (G q)).card ≤ B.card := by
    rw [show (∑ q∈Q, (B.filter (G q)).card) =
      ∑ b∈B, (Q.filter (fun q => G q b)).card from
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G]
    calc
      _ ≤ ∑ _b∈B, 1 := by
        apply sum_le_sum
        intro b hb
        apply card_le_one.mpr
        intro x hx y hy
        obtain ⟨xQ,xb⟩ := mem_filter.mp hx
        obtain ⟨yQ,yb⟩ := mem_filter.mp hy
        by_contra ne
        exact forbidden x (sub xQ) y (sub yQ) (hcl x xQ y yQ ne) b hb xb yb
      _ = _ := by simp
  by_contra! large
  have z : (∑ q∈Q, (A.filter (fun a => ¬G q a)).card) ≤ ∑ q∈Q, (B.filter (G q)).card := by
    apply sum_le_sum
    intro q hq
    have part := card_filter_add_card_filter_not (s:=A) (G q)
    have bound := large q (sub hq)
    omega
  omega
#print axioms clique_deletion
end CyclicLinkBound

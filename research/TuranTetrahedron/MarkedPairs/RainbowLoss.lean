import MixedDeficit

namespace Tetrahedron.MixedDeficit
open Finset
variable {V : Type*} [DecidableEq V]

/-- For an individual same-class pair, distinct pairs of outside neighbours
require distinct missing rainbow triples. -/
theorem pair_rectangle (H : Finset (Finset V)) (A B C : Finset V)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (free : ∀ K : Finset V, K.card=4 → ¬ K.powersetCard 3 ⊆ H)
    {p : Finset V} (hp : p ∈ A.powersetCard 2) :
    (neighbors H p B).card * (neighbors H p C).card ≤ ∑ q∈B ×ˢ C, (holes H A q).card := by
  classical
  obtain ⟨pa,ps⟩ := mem_powersetCard.mp hp
  obtain ⟨a,b,ab',rfl⟩ := card_eq_two.mp ps
  have aA : a∈A := pa (by simp)
  have bA : b∈A := pa (by simp)
  let R := neighbors H {a,b} B ×ˢ neighbors H {a,b} C
  have inc : R ⊆ B ×ˢ C := by
    intro q h
    obtain ⟨y,z⟩ := mem_product.mp h
    exact mem_product.mpr ⟨(mem_filter.mp y).1,(mem_filter.mp z).1⟩
  have positive (q) (hq : q∈R) : 1 ≤ (holes H A q).card := by
    obtain ⟨yb,hy⟩ := mem_filter.mp (mem_product.mp hq).1
    obtain ⟨zc,hz⟩ := mem_filter.mp (mem_product.mp hq).2
    have diff {S T : Finset V} (dis : Disjoint S T) {v w} (hv : v∈S) (hw : w∈T) : v≠w := by
      rintro rfl
      exact disjoint_left.mp dis hv hw
    apply card_pos.mpr
    rcases missing_rainbow H free ab' (diff ab aA yb) (diff ac aA zc)
      (diff ab bA yb) (diff ac bA zc) (diff bc yb zc) hy hz with h|h
    · exact ⟨a,mem_filter.mpr ⟨aA,h⟩⟩
    · exact ⟨b,mem_filter.mpr ⟨bA,h⟩⟩
  calc
    _ = ∑ _∈R, 1 := by simp [R]
    _ ≤ ∑ q∈R, (holes H A q).card := sum_le_sum positive
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inc (by simp)

/-- Losing fewer than k rainbow edges cannot buy even one pair more
than k outside neighbours when each of its two target classes has size ≤ k. -/
theorem small_rainbow_loss (H : Finset (Finset V)) (A B C : Finset V)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (free : ∀ K : Finset V, K.card=4 → ¬ K.powersetCard 3 ⊆ H)
    {k : ℕ} (bk : B.card ≤ k) (ck : C.card ≤ k)
    (loss : (∑ q∈B ×ˢ C, (holes H A q).card) < k)
    {p : Finset V} (hp : p ∈ A.powersetCard 2) :
    (neighbors H p B).card + (neighbors H p C).card ≤ k := by
  have h := (pair_rectangle H A B C ab ac bc free hp).trans_lt loss
  have b := (card_le_card (show neighbors H p B ⊆ B from filter_subset ..)).trans bk
  have c := (card_le_card (show neighbors H p C ⊆ C from filter_subset ..)).trans ck
  cases n : (neighbors H p B).card with
  | zero => omega
  | succ u =>
    cases m : (neighbors H p C).card with
    | zero => omega
    | succ v => rw [n,m] at h; nlinarith [Nat.zero_le (u*v)]

/-- Even with some rainbow triples missing, a sufficiently large two-colour
link still has neighbours in only one target class. -/
theorem unsplit_of_large_link (H : Finset (Finset V)) (A B C : Finset V)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (free : ∀ K : Finset V, K.card=4 → ¬ K.powersetCard 3 ⊆ H)
    {p : Finset V} (hp : p ∈ A.powersetCard 2)
    (large : (∑ q∈B ×ˢ C, (holes H A q).card) + 1 <
      (neighbors H p B).card + (neighbors H p C).card) :
    neighbors H p B = ∅ ∨ neighbors H p C = ∅ := by
  have h := pair_rectangle H A B C ab ac bc free hp
  by_contra! both
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr both.1)
  obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr both.2)
  rw [hu,hv] at h large
  nlinarith [Nat.zero_le (u*v)]

#print axioms unsplit_of_large_link
#print axioms small_rainbow_loss
end Tetrahedron.MixedDeficit

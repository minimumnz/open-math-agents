import BSDPrimeQuadrants

/-! Comparing the signed double character sum to the unweighted double sum. -/
namespace BSDCharacterQuadrants
noncomputable section
open BSDPrimeQuadrants

theorem weighted_split {p : ℕ} [Fact p.Prime] (h : p%4=3) (f : ZMod p → ℤ) :
    (∑ x, quadraticChar (ZMod p) x * f x) = ∑ x : Pos p, (f x.1-f (-x.1)) := by
  rw [split_sum h]
  simp only [quadraticChar_zero,zero_mul,zero_add]
  apply Finset.sum_congr rfl; intro x _
  rw [chi_neg h,x.2]; ring

theorem correction {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p%4=3) (hq : q%4=3)
    (S : ZMod p → ZMod q → ℤ) (symm : ∀ x y, S (-x) (-y)=S x y)
    (h0 : S 0 0=1) (hr : ∑ x, S x 0= -1) (hc : ∑ y, S 0 y= -1)
    (ht : ∑ x, ∑ y, S x y=1) :
    (∑ x, ∑ y, quadraticChar (ZMod p) x*quadraticChar (ZMod q) y*S x y)=
      4-4*∑ x : Pos p, ∑ y : Pos q, S x.1 (-y.1) := by
  have flip (x : ZMod p) (y : ZMod q) : S (-x) y=S x (-y) := by simpa using symm x (-y)
  let U := ∑ x : Pos p, ∑ y : Pos q, S x.1 y.1
  let V := ∑ x : Pos p, ∑ y : Pos q, S x.1 (-y.1)
  let A := ∑ x : Pos p, (S x.1 0+S (-x.1) 0)
  have hA : A= -2 := by rw [split_sum hp,h0] at hr; dsimp [A]; omega
  have H (x : Pos p) : (∑ y, S x.1 y)+(∑ y, S (-x.1) y)=
      (S x.1 0+S (-x.1) 0)+2*∑ y : Pos q, S x.1 y.1+2*∑ y : Pos q, S x.1 (-y.1) := by
    rw [split_sum hq (S x.1),split_sum hq (S (-x.1))]
    simp only [symm,flip,Finset.sum_add_distrib]; ring
  have hub : 2*U+2*V=4 := by
    rw [split_sum hp,hc] at ht
    simp only [H,Finset.sum_add_distrib,← Finset.mul_sum] at ht
    rw [← Finset.sum_add_distrib] at ht
    change -1+(A+2*U+2*V)=1 at ht
    omega
  have hW (x : ZMod p) : (∑ y, quadraticChar (ZMod p) x*quadraticChar (ZMod q) y*S x y)=
      quadraticChar (ZMod p) x * ∑ y : Pos q, (S x y.1-S x (-y.1)) := by
    simp only [mul_assoc,← Finset.mul_sum,weighted_split hq]
  simp_rw [hW]
  rw [weighted_split hp]
  simp only [Finset.sum_sub_distrib,symm,flip]
  change (U-V)-(V-U)=4-4*V
  omega
end
end BSDCharacterQuadrants

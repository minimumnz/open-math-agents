import BSDShortCubicField
import BSDShortTwoDivision

/-! Explicit rational halving on a short Weierstrass curve from a square in its cubic field. -/
namespace BSDShortCubicHalving
open BSDShortCubicField BSDShortTwoDivision BSDRankZeroIsogenyClass WeierstrassCurve WeierstrassCurve.Affine
noncomputable section

variable {a b : ℚ} [Fact (Irreducible (f a b))]

theorem no_root (x : ℚ) : x^3+a*x+b≠0 := by
  intro h
  have he : (f a b).IsRoot x := by simpa [Polynomial.IsRoot,BSDShortCubicField.f,Cubic.toPoly] using h
  have irr := (Fact.out : Irreducible (f a b))
  have hi := (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (show 2≤(f a b).natDegree by rw [degree]; decide) (by rw [degree])).mp irr
  exact (Multiset.notMem_zero x) (hi ▸ (Polynomial.mem_roots irr.ne_zero).mpr he)

theorem half [(short a b).IsElliptic] {x y : ℚ} (h : (short a b).Nonsingular x y)
    (hs : ∃ v : K a b, v^2=(x:K a b)-θ a b) :
    ∃ Q : (short a b).Point, 2 • Q=.some x y h := by
  obtain ⟨v,hv⟩ := hs
  obtain ⟨t,u,n,H⟩ := cubic a b v
  let w := (x:K a b)-θ a b
  have one : w^3+(2*u-(t:K a b)^2)*w^2+((u:K a b)^2-2*t*n)*w-(n:K a b)^2=0 := by
    dsimp [w]; rw [←hv]
    linear_combination (v^3+(t:K a b)*v^2+u*v+n)*H
  have eq : (y:K a b)^2=(x:K a b)^3+(a:K a b)*x+b := by exact_mod_cast equation.mp h.1
  have two : w^3-3*x*w^2+(3*(x:K a b)^2+a)*w-(y:K a b)^2=0 := by
    dsimp [w]; linear_combination -eq - root_eq a b
  obtain ⟨h0,h1,h2⟩ := shifted_independent a b x (y^2-n^2) (u^2-2*t*n-3*x^2-a) (2*u-t^2+3*x)
    (by push_cast; change _+_*w+_*w^2=0; linear_combination one-two)
  have hh := sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0)
  rcases hh with hn|hn
  · apply double_point h (t:=-t) (u:=u)
    · linear_combination -h2
    · rw [hn]; linear_combination h1
  · apply double_point h (t:=t) (u:=u)
    · linear_combination -h2
    · rw [hn]; linear_combination h1

end
end BSDShortCubicHalving

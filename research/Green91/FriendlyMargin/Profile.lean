import Mathlib

/-! Elementary optimization lemmas used in the interval certificate for MSS Assumption 1.5. -/
namespace FriendlyProfile
open Set

/-- Enclose the global maximum of a concave perturbation of a quadratic using
one certified function value and derivative. -/
theorem upper_tangent {v : ℝ → ℝ} (hv : ConcaveOn ℝ univ v) {s x : ℝ}
    (hd : HasDerivAt v s x) (y : ℝ) :
    -2*y^2+v y ≤ -2*x^2+v x+(s-4*x)^2/8 := by
  have h : v y ≤ v x+s*(y-x) := by
    rcases lt_trichotomy x y with xy|rfl|yx
    · have h := hv.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) xy hd
      rw [slope_def_field,div_le_iff₀ (sub_pos.mpr xy)] at h
      linarith
    · simp
    · have h := hv.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) yx hd
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr yx)] at h
      linarith
  nlinarith [sq_nonneg (4*y-s)]

/-- The profiled second derivative is the Schur complement after maximizing
in two separate coordinates. Its strict negativity certifies the full Hessian. -/
theorem hessian_negative (a b c d e : ℝ) (ha : a<0) (hb : b<0)
    (h : e-c^2/a-d^2/b<0) (x y t : ℝ) (nz : x≠0 ∨ y≠0 ∨ t≠0) :
    a*x^2 + b*y^2 + 2*c*x*t + 2*d*y*t + e*t^2 < 0 := by
  by_cases ht : t=0
  · subst t; rcases nz with hx|hy|h0
    · nlinarith [mul_neg_of_neg_of_pos ha (sq_pos_of_ne_zero hx),
        mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg y)]
    · nlinarith [mul_neg_of_neg_of_pos hb (sq_pos_of_ne_zero hy),
        mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg x)]
    · exact (h0 rfl).elim
  have eq : a*x^2 + b*y^2 + 2*c*x*t + 2*d*y*t + e*t^2 =
      a*(x+c*t/a)^2 + b*(y+d*t/b)^2 + (e-c^2/a-d^2/b)*t^2 := by
    field_simp [ha.ne,hb.ne]; ring
  rw [eq]
  linarith [mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg (x+c*t/a)),
    mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg (y+d*t/b)),
    mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero ht)]

/-- Profiling each coordinate contributes strictly less than four units of
curvature, while twice the entropy contributes at most minus eight. -/
theorem profile_negative {b u v : ℝ} (hb : 0<b) (hb' : b<1) (hu : u<4) (hv : v<4) :
    -2/(b*(1-b))+u+v<0 := by
  have pos : 0<b*(1-b) := mul_pos hb (by linarith)
  have h : -2/(b*(1-b)) ≤ -8 := (div_le_iff₀ pos).mpr (by nlinarith [sq_nonneg (2*b-1)])
  linarith

#print axioms upper_tangent
#print axioms hessian_negative
#print axioms profile_negative
end FriendlyProfile

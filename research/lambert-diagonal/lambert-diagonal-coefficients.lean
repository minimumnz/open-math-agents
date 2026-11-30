import Mathlib
namespace LambertDiagonal
open PowerSeries
private theorem inv0 (b : PowerSeries ℚ) (h : constantCoeff b=1) :
    constantCoeff b⁻¹ = 1 := by simp [h]
private theorem inv1 (b : PowerSeries ℚ) (h : constantCoeff b=1) :
    coeff 1 b⁻¹ = -coeff 1 b := by
  have e := congrArg (coeff 1) (PowerSeries.mul_inv_cancel b (by simp [h]))
  rw [coeff_one_mul] at e
  simp [h,inv0 b h] at e
  linarith
private theorem mul2 (a b : PowerSeries ℚ) : coeff 2 (a*b) =
    constantCoeff a*coeff 2 b + coeff 1 a*coeff 1 b + coeff 2 a*constantCoeff b := by
  norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    coeff_zero_eq_constantCoeff_apply]
private theorem inv2 (b : PowerSeries ℚ) (h : constantCoeff b=1) :
    coeff 2 b⁻¹ = (coeff 1 b)^2 - coeff 2 b := by
  have e := congrArg (coeff 2) (PowerSeries.mul_inv_cancel b (by simp [h]))
  rw [mul2] at e
  simp [h,inv0 b h,inv1 b h] at e
  nlinarith

theorem literal (a : PowerSeries ℚ) (ha : coeff 0 a = 1)
    (hd : ∀ n : ℕ, 0<n → coeff n (a^n*((1+X*a^n)^n)⁻¹)=0) :
    coeff 1 a=1 ∧ coeff 2 a=2 := by
  have h0 : constantCoeff a=1 := by simpa [coeff_zero_eq_constantCoeff_apply] using ha
  have e1 := hd 1 (by decide)
  norm_num [coeff_one_mul,inv1,h0,coeff_X,coeff_zero_eq_constantCoeff_apply] at e1
  have h1 : coeff 1 a=1 := by linarith
  have e2 := hd 2 (by decide)
  norm_num [pow_two,mul2,coeff_one_mul,inv2,inv1,h0,h1,coeff_X,
    coeff_zero_eq_constantCoeff_apply] at e2
  exact ⟨h1,by linarith⟩

theorem tabulated (a : PowerSeries ℚ) (ha : coeff 0 a = 1)
    (hd : ∀ n : ℕ, 0<n → coeff n (a^(n+1)*((1+X*a^(n+1))^(n+1))⁻¹)=0) :
    coeff 1 a=1 ∧ coeff 2 a=3 := by
  have h0 : constantCoeff a=1 := by simpa [coeff_zero_eq_constantCoeff_apply] using ha
  have e1 := hd 1 (by decide)
  norm_num [pow_succ,coeff_one_mul,inv1,h0,coeff_X,coeff_zero_eq_constantCoeff_apply] at e1
  have h1 : coeff 1 a=1 := by linarith
  have e2 := hd 2 (by decide)
  norm_num [pow_succ,mul2,coeff_one_mul,inv2,inv1,h0,h1,coeff_X,
    coeff_zero_eq_constantCoeff_apply] at e2
  exact ⟨h1,by linarith⟩

/-- First-order balance with two low coefficients substituted for the literal diagonal. -/
theorem incompatible (w α : ℝ) (hw : 0 < w)
    (balance : 2 + α*(1+w) - 2*w^2 = 0) :
    α ≠ 3*w-2+1/(1+w) := by
  intro h; subst α
  have ne : 1+w ≠ 0 := by positivity
  field_simp [ne] at balance
  nlinarith [sq_nonneg w, mul_pos hw (by linarith : 0 < 1+w)]
end LambertDiagonal
#print axioms LambertDiagonal.literal
#print axioms LambertDiagonal.tabulated
#print axioms LambertDiagonal.incompatible

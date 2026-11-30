import Mathlib

namespace ThreeFree
open Filter

private theorem geo {r : ℝ} (h : 0 ≤ r) (h' : r < 1) :
    HasSum (fun k : ℕ => r^(k+1)) (r/(1-r)) := by
  simpa [pow_succ,div_eq_mul_inv,mul_comm] using
    (hasSum_geometric_of_lt_one h h').mul_left r

/-- Exact mass and first scalar moment for either branch, indexed by exponent k+1. -/
theorem branch_weights :
    HasSum (fun k : ℕ => (1/3 : ℝ)^(k+1)) (1/2) ∧
    HasSum (fun k : ℕ => (1/9 : ℝ)^(k+1)) (1/8) := by
  constructor
  · convert geo (r:=1/3) (by norm_num) (by norm_num) using 1; norm_num
  · convert geo (r:=1/9) (by norm_num) (by norm_num) using 1; norm_num

/-- The mean of the two exact forward maps at their residue-class weights. -/
theorem block_first_moment (x y : ℝ) :
    HasSum (fun k : ℕ => (1/3 : ℝ)^(k+1)*(y+(x+y))) (x/2+y) ∧
    HasSum (fun k : ℕ => (1/3 : ℝ)^(k+1)*
      ((1/3 : ℝ)^(k+1)*(x+y)+(1/3 : ℝ)^(k+1)*(x+2*y))) (x/4+3*y/8) := by
  constructor
  · rw [show x/2+y=(1/2)*(y+(x+y)) by ring]
    exact branch_weights.1.mul_right _
  · rw [show x/4+3*y/8=(1/8)*((x+y)+(x+2*y)) by ring]
    apply (branch_weights.2.mul_right ((x+y)+(x+2*y))).congr
    intro S
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    rw [show (1/9 : ℝ)=(1/3)*(1/3) by norm_num,mul_pow]
    ring

noncomputable def meanBlock (v : ℝ × ℝ) := (v.1/2+v.2, v.1/4+3*v.2/8)
def height (v : ℝ × ℝ) := 4*v.1+7*v.2

theorem mean_contracts (v : ℝ × ℝ) (hx : 0 ≤ v.1) (_hy : 0 ≤ v.2) :
    height (meanBlock v) ≤ (53/56)*height v := by
  dsimp [meanBlock,height]; linarith

theorem iterated_moment (t : ℕ) (v : ℝ × ℝ) (hx : 0 ≤ v.1) (hy : 0 ≤ v.2) :
    height (meanBlock^[t] v) ≤ (53/56)^t*height v := by
  induction t generalizing v with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply,pow_succ,mul_assoc]
    apply le_trans (ih (meanBlock v) (by dsimp [meanBlock]; positivity)
      (by dsimp [meanBlock]; positivity))
    exact mul_le_mul_of_nonneg_left (mean_contracts v hx hy) (by positivity)

/-- Exponential moments for the cost of one unrestricted initial exponent
and one unit-pair block, respectively, at base 3/2. -/
theorem cost_moments :
    HasSum (fun k : ℕ => (2/3 : ℝ)*(1/3)^k*(3/2)^k) (4/3) ∧
    HasSum (fun k : ℕ => (2:ℝ)*(1/3)^(k+1)*(3/2)^(k+1)) 2 := by
  have half : (1/3 : ℝ)*(3/2)=1/2 := by norm_num
  constructor
  · have H := (hasSum_geometric_of_lt_one (r:=(1/2 : ℝ)) (by norm_num) (by norm_num)).mul_left (2/3)
    convert H using 1 <;> first | rfl | (funext k; rw [mul_assoc,← mul_pow,half]) | norm_num
  · have H := (geo (r:=(1/2 : ℝ)) (by norm_num) (by norm_num)).mul_left 2
    convert H using 1 <;> first | rfl | (funext k; rw [mul_assoc,← mul_pow,half]) | norm_num

/-- Rational margins used to pass from the finite box estimate to exponent 1/400. -/
theorem power_margins :
    (39/40 : ℚ)^400 < 1/3^8 ∧ (265/273 : ℚ)^400 < 1/3^8 ∧
    (32/81 : ℚ)^400 < 1/3^8 ∧ (1/81 : ℚ)^400 < 1/3^8 := by
  decide +kernel

end ThreeFree

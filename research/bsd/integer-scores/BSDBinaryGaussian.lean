import Mathlib

/-! Poisson inversion on a positive binary quadratic form in completed-square coordinates. -/
namespace BSDBinaryGaussian
open Real
noncomputable section

def gauss (a x : ℝ) := Real.exp (-Real.pi*a*x^2)
private def phase (x : ℝ) := Complex.exp ((-2*Real.pi*x:ℝ)*Complex.I)

theorem summable_gauss {a : ℝ} (ha : 0<a) : Summable (fun n : ℤ ↦ gauss a n) := by
  simpa [gauss,mul_assoc] using summable_pow_mul_jacobiTheta₂_term_bound 0 ha 0

private theorem norm_phase (x : ℝ) : ‖phase x‖=1 := by
  simp [phase,Complex.norm_exp]

private theorem poisson {a : ℝ} (ha : 0<a) (z : ℝ) :
    (∑' n : ℤ, (gauss a n:ℂ)*phase (z*n)) =
    ((1/Real.sqrt a : ℝ):ℂ) * ∑' n : ℤ, (gauss (1/a) (n+z):ℂ) := by
  have h := Complex.tsum_exp_neg_quadratic (a:=(a:ℂ)) (by simpa using ha) (-Complex.I*z)
  have root : (a:ℂ)^(1/2:ℂ)=(Real.sqrt a:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow ha.le]; norm_num
  rw [root] at h
  push_cast
  convert h using 1
  · apply tsum_congr; intro n
    simp only [gauss,phase,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_intCast,Complex.ofReal_ofNat,←Complex.exp_add]
    congr 1; ring
  · congr 1; apply tsum_congr; intro n
    simp only [gauss,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_intCast,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one]
    rw [show Complex.I*(-Complex.I*z)=z by linear_combination -(z:ℂ)*Complex.I_sq]
    congr 1; ring

private def mixed (a h b : ℝ) (y k : ℤ) : ℂ :=
  (gauss h y:ℂ)*(gauss a k:ℂ)*phase (b*k*y)

private theorem mixed_sum {a h : ℝ} (ha : 0<a) (hh : 0<h) (b : ℝ) :
    Summable (fun p : ℤ × ℤ ↦ mixed a h b p.1 p.2) := by
  apply Summable.of_norm_bounded ((summable_gauss hh).mul_of_nonneg (summable_gauss ha)
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le))
  intro ⟨y,k⟩
  simp only [mixed,norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ gauss h y from (Real.exp_pos _).le),
    abs_of_nonneg (show 0 ≤ gauss a k from (Real.exp_pos _).le),le_refl]

private def mixedTheta (a h b : ℝ) := ∑' y : ℤ, ∑' k : ℤ, mixed a h b y k

private theorem swap {a h : ℝ} (ha : 0<a) (hh : 0<h) (b : ℝ) :
    mixedTheta a h b=mixedTheta h a b := by
  unfold mixedTheta
  have hs : Summable (Function.uncurry (mixed a h b)) := mixed_sum ha hh b
  calc
    _ = ∑' k : ℤ, ∑' y : ℤ, mixed a h b y k := hs.tsum_comm.symm
    _ = _ := by
      apply tsum_congr; intro k; apply tsum_congr; intro y
      simp only [mixed]; rw [mul_comm (gauss h y:ℂ),mul_right_comm b]

def theta (a h b : ℝ) := ∑' y : ℤ, ∑' x : ℤ, gauss h y*gauss a (x+b*y)

private theorem transform_x {a : ℝ} (ha : 0<a) (h b : ℝ) :
    mixedTheta a h b = ((1/Real.sqrt a : ℝ):ℂ)*(theta (1/a) h b:ℂ) := by
  unfold mixedTheta theta
  simp only [Complex.ofReal_tsum,Complex.ofReal_mul]
  rw [←tsum_mul_left]; apply tsum_congr; intro y
  rw [tsum_mul_left]
  calc
    _ = (gauss h y:ℂ) * ∑' k : ℤ, (gauss a k:ℂ)*phase ((b*y)*k) := by
      rw [←tsum_mul_left]; apply tsum_congr; intro k; simp only [mixed]; rw [mul_assoc,mul_right_comm b]
    _ = _ := by rw [poisson ha]; ring

theorem inversion {a h : ℝ} (ha : 0<a) (hh : 0<h) (b : ℝ) :
    theta a h b = 1/(Real.sqrt a * Real.sqrt h)*theta (1/h) (1/a) b := by
  have hs := swap (one_div_pos.mpr ha) hh b
  rw [transform_x (one_div_pos.mpr ha),transform_x hh] at hs
  norm_cast at hs
  rw [one_div_one_div,Real.sqrt_div zero_le_one,Real.sqrt_one,one_div_one_div] at hs
  field_simp [Real.sqrt_ne_zero'.mpr ha,Real.sqrt_ne_zero'.mpr hh] at hs ⊢
  linarith

end
end BSDBinaryGaussian

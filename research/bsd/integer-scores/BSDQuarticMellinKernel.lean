import BSDCubicMellinKernel

/-! Quartic logarithmic weights and a sharper bound for the first negative
Fourier terms of the rank-four even congruent twist. -/
namespace BSDQuarticMellinKernel
open MeasureTheory Set Real BSDWeightedMellinBounds
noncomputable section

private theorem power_exp {x : ℝ} (hx : 0≤x) (d : ℕ) (hd : 0<d) :
    x^d*(Real.exp 1)^d ≤ (d:ℝ)^d*Real.exp x := by
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have h : x/(d:ℝ) ≤ Real.exp (x/d-1) := by linarith [Real.add_one_le_exp (x/d-1)]
  have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos 1).le
  rw [← Real.exp_add,sub_add_cancel] at hm
  have hh : x*Real.exp 1 ≤ (d:ℝ)*Real.exp (x/d) := by
    field_simp at hm; linarith
  have he : (Real.exp (x/d))^d=Real.exp x := by
    rw [←Real.exp_nat_mul]; congr 1; field_simp
  simpa [mul_pow,he] using pow_le_pow_left₀ (mul_nonneg hx (Real.exp_pos _).le) hh d

theorem log_four {t : ℝ} (ht : 1≤t) : (Real.log t)^4≤5*(t-1) := by
  let x := Real.log t
  have hx : 0≤x := Real.log_nonneg ht
  have hex : Real.exp x=t := Real.exp_log (by linarith)
  change x^4≤5*(t-1)
  by_cases h : x≤10/3
  · have hc := BSDCubicMellinKernel.log_cube ht
    change 2/3*x^3≤t-1 at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (pow_nonneg hx 3)]
  · have h3 : Real.exp 1^3 ≤ t := by rw [←Real.exp_nat_mul,←hex]; apply Real.exp_le_exp.mpr; norm_num; linarith
    have hb : 20≤t := by
      have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.718) (by linarith [Real.exp_one_gt_d9] : 2.718≤Real.exp 1) 3
      norm_num at h1 h3; linarith
    have h4 := power_exp hx 4 (by decide)
    rw [hex] at h4
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.718) (by linarith [Real.exp_one_gt_d9] : 2.718≤Real.exp 1) 4
    have H := mul_le_mul_of_nonneg_left h1 (pow_nonneg hx 4)
    norm_num at h4 H
    linarith

theorem log_eight {t : ℝ} (ht : 1≤t) : (Real.log t)^8≤6400*(t-1) := by
  let x := Real.log t
  have hx : 0≤x := Real.log_nonneg ht
  have hex : Real.exp x=t := Real.exp_log (by linarith)
  change x^8≤6400*(t-1)
  by_cases h : x≤5
  · have h4 := log_four ht
    have h5 := pow_le_pow_left₀ hx h 4
    change x^4≤_ at h4
    nlinarith [mul_le_mul_of_nonneg_right h5 (pow_nonneg hx 4)]
  · have h5 : (Real.exp 1)^5≤t := by rw [←Real.exp_nat_mul,←hex]; apply Real.exp_le_exp.mpr; norm_num; linarith
    have h1 : (2.7:ℝ)≤Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hb : 100≤t := by
      have H := pow_le_pow_left₀ (by norm_num) h1 5
      norm_num at H h5; linarith
    have h8 := power_exp hx 8 (by decide)
    rw [hex] at h8
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1 8) (pow_nonneg hx 8)
    norm_num at H h8; linarith

def quartic : Weight where
  val t := (Real.log t)^4/5
  measurable := by fun_prop
  nonneg t := by positivity
  bound t ht := by linarith [log_four ht]

private theorem affine_cap {v t : ℝ} (hv : 0<v) (ht : 1≤t) :
    quartic.val t ≤ 8/v+8*v*(t-1) := by
  have h := log_eight ht
  have hsq : quartic.val t^2≤256*(t-1) := by
    change ((Real.log t)^4/5)^2 ≤ _
    nlinarith only [h]
  apply (le_of_mul_le_mul_left ?_ hv)
  field_simp [hv.ne']
  nlinarith [sq_nonneg (v*quartic.val t-16), mul_le_mul_of_nonneg_left hsq (sq_nonneg v)]

theorem integral_cap {v a : ℝ} (hv : 0<v) (ha : 0<a) :
    J quartic a ≤ (8*a/v+8*v)*Real.exp (-a)/a^2 := by
  let f := fun t : ℝ ↦ Real.exp (-a*t)*(8/v)
  let g := fun t : ℝ ↦ (Real.exp (-a*t)*(t-1))*(8*v)
  have hf : IntegrableOn f (Ioi 1) := (exp_neg_integrableOn_Ioi 1 ha).mul_const _
  have hg : IntegrableOn g (Ioi 1) := (OMACM2.cm2Ia_integrableOn_major ha).mul_const _
  calc
    _ ≤ ∫ t in Ioi (1:ℝ), f t+g t := by
      apply setIntegral_mono_on (integrable quartic ha) (hf.add hg) measurableSet_Ioi
      intro t ht
      have h := mul_le_mul_of_nonneg_left (affine_cap hv ht.le) (Real.exp_pos (-a*t)).le
      dsimp [f,g]; linarith
    _ = _ := by
      rw [integral_add hf hg]
      dsimp [f,g]
      rw [integral_mul_const,integral_mul_const,OMACM2.cm2Ia_integral_major ha,
        integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
      simp only [mul_one]; field_simp

theorem scale_bounds :
    (1/18640:ℝ)≤OMARN.leadN_kappa 29274 ∧ OMARN.leadN_kappa 29274≤1/18630 := by
  constructor <;> norm_num [OMARN.leadN_kappa] <;> linarith [Real.pi_gt_d4,Real.pi_lt_d4]

end
end BSDQuarticMellinKernel

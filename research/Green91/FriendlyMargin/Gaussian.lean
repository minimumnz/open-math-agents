import Mathlib

/-! Calculus for the angular integral used in the friendly-bisection certificate.
The parameter a is the square root of (1-b)/b for interior overlap b. -/
namespace FriendlyGaussian
open Real Filter MeasureTheory Set
open scoped Topology Interval

noncomputable def Q (z : ℝ) := 1/2 - (∫ v in (0:ℝ)..z, exp (-v^2))/√π
private noncomputable def kernel (z t : ℝ) := exp (-(z^2)*(1+t^2))/(1+t^2)
noncomputable def F (a z : ℝ) := Q z - (∫ t in (0:ℝ)..a, kernel z t)/π

private theorem ftc {f : ℝ → ℝ} (hc : Continuous f) (a b : ℝ) :
    HasDerivAt (fun y => ∫ x in a..y, f x) (f b) b :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem Q_derivative (z : ℝ) : HasDerivAt Q (-exp (-z^2)/√π) z := by
  have h := (ftc (f := fun v : ℝ => exp (-v^2)) (by fun_prop) 0 z).div_const (√π)
  unfold Q
  simpa only [neg_div] using h.const_sub (1/2:ℝ)

private theorem continuous_kernel (z : ℝ) : Continuous (kernel z) := by
  unfold kernel
  exact Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)

theorem angular_derivative (a z : ℝ) :
    HasDerivAt (fun t => F t z) (-exp (-(z^2)*(1+a^2))/((1+a^2)*π)) a := by
  have h := ((ftc (continuous_kernel z) 0 a).div_const π).const_sub (Q z)
  change HasDerivAt (fun t => F t z) (-(kernel z a / π)) a at h
  simpa only [kernel,div_div,neg_div] using h

private theorem kernel_diff (z t : ℝ) :
    HasDerivAt (fun x => kernel x t) (-2*z*exp (-(z^2)*(1+t^2))) z := by
  unfold kernel
  have h := (((((hasDerivAt_id z).pow 2).neg.mul_const (1+t^2)).exp).div_const (1+t^2))
  change HasDerivAt (fun x : ℝ => exp (-(x^2)*(1+t^2))/(1+t^2))
    (exp (-(z^2)*(1+t^2)) * (-(2*z^1*1)*(1+t^2))/(1+t^2)) z at h
  exact h.congr_deriv (by field_simp [show 1+t^2 ≠ 0 by positivity])

private theorem integral_diff (a z : ℝ) :
    HasDerivAt (fun y => ∫ t in (0:ℝ)..a, kernel y t)
      (∫ t in (0:ℝ)..a, -2*z*exp (-(z^2)*(1+t^2))) z := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := kernel)
    (F' := fun x t => -2*x*exp (-(x^2)*(1+t^2))) (s := Metric.ball z 1)
    (bound := fun _ => 2*(|z|+1)) (Metric.ball_mem_nhds _ (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact .of_forall fun y => (continuous_kernel y).aestronglyMeasurable
  · exact (continuous_kernel z).intervalIntegrable _ _
  · exact (show Continuous (fun t : ℝ => -2*z*exp (-(z^2)*(1+t^2))) by fun_prop).aestronglyMeasurable
  · filter_upwards with t _ x hx
    have dist : |x-z|<1 := by simpa [Real.dist_eq] using hx
    have ax : |x| ≤ |z|+1 := by linarith [abs_sub_abs_le_abs_sub x z]
    have ex : exp (-(x^2)*(1+t^2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x*t),sq_nonneg x])
    simp only [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (exp_pos _)]
    calc 2*|x| *exp _ ≤ 2*|x| *1 := by gcongr
         _ ≤ _ := by linarith
  · exact intervalIntegrable_const
  · exact .of_forall fun t _ x _ => kernel_diff x t

theorem threshold_derivative (a z : ℝ) :
    HasDerivAt (F a) (-2*exp (-z^2)*Q (a*z)/√π) z := by
  have d := (Q_derivative z).sub ((integral_diff a z).div_const π)
  have ex (t : ℝ) : -2*z*exp (-(z^2)*(1+t^2)) =
      (-2*z*exp (-z^2))*exp (-(z*t)^2) := by
    rw [mul_assoc (-2*z),← exp_add]; ring_nf
  have scale := intervalIntegral.smul_integral_comp_mul_left (fun v : ℝ => exp (-v^2)) (a:=0) (b:=a) z
  simp only [smul_eq_mul,mul_zero] at scale
  have sq := Real.sq_sqrt pi_pos.le
  change HasDerivAt (F a) (-exp (-z^2)/√π - (∫ t in (0:ℝ)..a, -2*z*exp (-(z^2)*(1+t^2))) / π) z at d
  suffices he : -exp (-z^2)/√π - (∫ t in (0:ℝ)..a, -2*z*exp (-(z^2)*(1+t^2))) / π =
      -2*exp (-z^2)*Q (a*z)/√π by rw [← he]; exact d
  rw [intervalIntegral.integral_congr (fun t _ => ex t),intervalIntegral.integral_const_mul]
  unfold Q
  rw [mul_comm a z,← scale]
  field_simp [pi_pos.ne', (Real.sqrt_pos.mpr pi_pos).ne']
  ring_nf
  rw [sq]

noncomputable def aspect (b : ℝ) := √((1-b)/b)
noncomputable def overlap (b z : ℝ) := F (aspect b) z

/-- Plackett's derivative in the overlap coordinate, from the angular integral. -/
theorem overlap_derivative {b : ℝ} (lo : 0<b) (hi : b<1) (z : ℝ) :
    HasDerivAt (fun s => overlap s z) (exp (-(z^2)/b)/(2*π*√(b*(1-b)))) b := by
  have pos : 0<(1-b)/b := div_pos (by linarith) lo
  have ap : 0<aspect b := sqrt_pos.mpr pos
  have asq : (aspect b)^2=(1-b)/b := sq_sqrt pos.le
  have one : 1+(aspect b)^2=1/b := by rw [asq]; field_simp; ring
  have sqrt_eq : √(b*(1-b)) = b*aspect b := by
    apply (sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    calc
      b*(1-b) = b^2*((1-b)/b) := by field_simp
      _ = _ := by rw [← asq]; ring
  have da := ((((hasDerivAt_id b).const_sub (1:ℝ)).div (hasDerivAt_id b) lo.ne').sqrt pos.ne')
  have h := (angular_derivative (aspect b) z).comp b da
  apply h.congr_deriv
  change -exp (-(z^2)*(1+(aspect b)^2))/((1+(aspect b)^2)*π) *
    (((-1*b-(1-b)*1)/b^2)/(2*aspect b)) = _
  rw [one,sqrt_eq,show -(z^2)*(1/b) = -(z^2)/b by ring]
  field_simp [lo.ne',ap.ne',pi_pos.ne']; ring

theorem overlap_threshold (b z : ℝ) :
    HasDerivAt (overlap b) (-2*exp (-z^2)*Q (aspect b*z)/√π) z :=
  threshold_derivative _ _

theorem Q_tail (z : ℝ) :
    Q z = (∫ x in Ioi z, exp (-x^2))/√π := by
  have hi : Integrable (fun x : ℝ => exp (-x^2)) := by simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
  have add := intervalIntegral.integral_interval_add_Ioi (a:=0) (b:=z) hi.integrableOn hi.integrableOn
  have half : (∫ x in Ioi (0:ℝ), exp (-x^2)) = √π/2 := by simpa using integral_gaussian_Ioi 1
  rw [half] at add
  unfold Q
  field_simp [(sqrt_pos.mpr pi_pos).ne']
  linarith

theorem Q_probability (z : ℝ) :
    (ProbabilityTheory.gaussianReal 0 (1/2) (Ioi z)).toReal = Q z := by
  have pdf (x : ℝ) : ProbabilityTheory.gaussianPDFReal 0 (1/2) x = (√π)⁻¹*exp (-x^2) := by
    norm_num [ProbabilityTheory.gaussianPDFReal,show (2:ℝ)*π/2=π by ring,
      show (2:ℝ)*π*2⁻¹=π by ring] <;> field_simp
  rw [ProbabilityTheory.gaussianReal_apply_eq_integral _ (by norm_num),Q_tail]
  simp_rw [pdf]
  rw [integral_const_mul,ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The integral evaluated by the interval verifier and the angular quadrature
used for its independent cross-check agree for every real threshold. -/
theorem evaluator_eq {a : ℝ} (ha : 0<a) (z : ℝ) :
    F a z = arctan (1/a)/π -
      (∫ v in (0:ℝ)..z, 2*exp (-v^2)*Q (a*v))/√π := by
  have qcont : Continuous Q := continuous_iff_continuousAt.mpr (fun x => (Q_derivative x).continuousAt)
  have cont : Continuous (fun v : ℝ => -2*exp (-v^2)*Q (a*v)/√π) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=z) (fun v _ => threshold_derivative a v) (cont.intervalIntegrable 0 z)
  have init : F a 0 = arctan (1/a)/π := by
    simp only [F,Q,kernel,intervalIntegral.integral_same,zero_div,sub_zero,zero_pow (by decide : 2≠0),neg_zero,zero_mul,exp_zero,
      integral_one_div_one_add_sq, arctan_zero,one_div a,arctan_inv_of_pos ha]
    field_simp [pi_pos.ne'] <;> ring
  rw [init] at h
  have convertInt : (∫ v in (0:ℝ)..z, -2*exp (-v^2)*Q (a*v)/√π) =
      -(∫ v in (0:ℝ)..z, 2*exp (-v^2)*Q (a*v))/√π := by
    simp only [neg_mul, neg_div, intervalIntegral.integral_neg, intervalIntegral.integral_div]
  rw [convertInt,neg_div] at h
  linarith
#print axioms Q_probability
#print axioms evaluator_eq
#print axioms overlap_threshold
#print axioms overlap_derivative
end FriendlyGaussian

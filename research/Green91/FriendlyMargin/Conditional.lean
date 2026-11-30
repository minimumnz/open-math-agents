import Joint

namespace FriendlyGaussian
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology

noncomputable def conditionalTail (c a z : ℝ) :=
  ∫ t, Q (c*z + a*|t|) ∂halfVarianceNormal

private theorem qc : Continuous Q :=
  continuous_iff_continuousAt.mpr fun z => (Q_derivative z).continuousAt

private theorem qbound (z : ℝ) : ‖Q z‖ ≤ 1 := by
  rw [← Q_probability, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa [halfVarianceNormal] using
    (show halfVarianceNormal (Ioi z) ≤ 1 from prob_le_one)))

private theorem conditional_deriv_integral (c a z : ℝ) :
    HasDerivAt (conditionalTail c a)
      (∫ t, (-exp (-(c*z+a*|t|)^2)/√π)*c ∂halfVarianceNormal) z := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := halfVarianceNormal)
    (F := fun x t : ℝ => Q (c*x+a*|t|)) (F' := fun x t => (-exp (-(c*x+a*|t|)^2)/√π)*c)
    (s := univ) (bound := fun _ => |c|/√π) univ_mem ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · exact .of_forall fun x => (qc.comp (by fun_prop)).aestronglyMeasurable
  · apply (integrable_const (1:ℝ)).mono' (qc.comp (by fun_prop)).aestronglyMeasurable
    exact .of_forall fun t => qbound _
  · exact (show Continuous _ by fun_prop).aestronglyMeasurable
  · filter_upwards with t x _
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos (exp_pos _),
      abs_of_nonneg (sqrt_nonneg _)]
    calc exp _ / √π * |c| ≤ 1 / √π * |c| := by
           gcongr
           exact exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
         _ = _ := by ring
  · exact .of_forall fun t x _ => by
      simpa [Function.comp_def] using (Q_derivative _).comp x (((hasDerivAt_id x).const_mul c).add_const (a*|t|))

private theorem shifted_tail {c : ℝ} (hc : 0<c) (d : ℝ) :
    (∫ t in Ioi (0:ℝ), exp (-(c*t+d)^2)) = c⁻¹ * (Q d * √π) := by
  have scale := integral_comp_mul_left_Ioi (fun x : ℝ => exp (-(x+d)^2)) 0 hc
  simp only [mul_zero, smul_eq_mul] at scale
  rw [scale, Q_tail, div_mul_cancel₀ _ (sqrt_pos.mpr pi_pos).ne']
  congr 1
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  rw [← integral_add_right_eq_self (fun x : ℝ => (Ioi d).indicator (fun u : ℝ => exp (-u^2)) x) d]
  apply integral_congr_ae
  exact .of_forall fun x => by
    by_cases hx : 0 < x
    · simp [indicator_of_mem, mem_Ioi, hx, show d < x+d by linarith]
    · simp [mem_Ioi, hx, show ¬d < x+d by linarith]

theorem conditional_derivative {c : ℝ} (hc : 0<c) (a z : ℝ) (hsq : c^2=1+a^2) :
    HasDerivAt (conditionalTail c a) (-2*exp (-z^2)*Q (a*z)/√π) z := by
  apply (conditional_deriv_integral c a z).congr_deriv
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have pdf (t : ℝ) : gaussianPDFReal 0 (1/2) t = (√π)⁻¹ * exp (-t^2) := by
    norm_num [gaussianPDFReal, show (2:ℝ)*π*2⁻¹=π by ring]; field_simp
  have sq (t : ℝ) : t^2+(c*z+a*t)^2=z^2+(c*t+a*z)^2 := by
    linear_combination (z^2-t^2)*hsq
  have point (t : ℝ) : gaussianPDFReal 0 (1/2) t • ((-exp (-(c*z+a*|t|)^2)/√π)*c) =
      ((-c/π)*exp (-z^2))*exp (-(c*|t|+a*z)^2) := by
    rw [pdf, smul_eq_mul]
    have comb : exp (-t^2)*exp (-(c*z+a*|t|)^2)=exp (-z^2)*exp (-(c*|t|+a*z)^2) := by
      rw [← exp_add, ← exp_add]
      congr 1
      have h := sq |t|
      rw [sq_abs] at h
      linarith
    calc
      _ = (-c/(√π)^2)*(exp (-t^2)*exp (-(c*z+a*|t|)^2)) := by ring
      _ = _ := by rw [sq_sqrt pi_pos.le, comb]; ring
  simp_rw [point]
  rw [integral_const_mul, integral_comp_abs (f := fun t => exp (-(c*t+a*z)^2)),
    shifted_tail hc, ← sq_sqrt pi_pos.le, sqrt_sq (sqrt_nonneg π)]
  field_simp [(sqrt_pos.mpr pi_pos).ne',hc.ne']

private theorem qlimit : Tendsto Q atTop (𝓝 0) := by
  simp_rw [funext Q_tail]
  simpa using (tendsto_integral_Ioi_zero (f := fun t : ℝ => exp (-t^2)) (μ := volume)
    (tendsto_id (α := ℝ))).div_const (√π)

private theorem conditional_limit {c : ℝ} (hc : 0<c) (a : ℝ) :
    Tendsto (conditionalTail c a) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := halfVarianceNormal)
    (F := fun z t : ℝ => Q (c*z+a*|t|)) (f := fun _ => 0) (fun _ => 1)
    (.of_forall fun z => (qc.comp (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun z => .of_forall fun t => qbound _) (integrable_const _)
    (.of_forall fun t => qlimit.comp (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hc)))
  change Tendsto (fun z => ∫ t, Q (c*z+a*|t|) ∂halfVarianceNormal) atTop (𝓝 0)
  simpa using h

private theorem angular_limit {a : ℝ} (ha : 0 ≤ a) : Tendsto (F a) atTop (𝓝 0) := by
  let k (z t : ℝ) := exp (-(z^2)*(1+t^2))/(1+t^2)
  have kd (t : ℝ) : Tendsto (fun z => k z t) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop (α := ℝ) (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop_of_neg
      (neg_lt_zero.mpr (by positivity : 0<1+t^2))
    have he (z : ℝ) : -(1+t^2)*z^2 = -(z^2)*(1+t^2) := by ring
    simpa only [Function.comp_def, he, zero_div, k] using (tendsto_exp_atBot.comp h).div_const (1+t^2)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc 0 a))
    (F := k) (f := fun _ => 0) (fun _ => 1)
    (.of_forall fun z => (show Continuous (k z) by
      unfold k; exact Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)).aestronglyMeasurable)
    (.of_forall fun z => .of_forall fun t => by
      dsimp [k]
      rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
      exact (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))).trans (by nlinarith [sq_nonneg t]))
    (integrable_const _) (.of_forall kd)
  change Tendsto (fun z => Q z - (∫ t in (0:ℝ)..a, k z t)/π) atTop (𝓝 0)
  simp_rw [intervalIntegral.integral_of_le ha]
  simpa using qlimit.sub (h.div_const π)

theorem conditional_eq_angular {c a : ℝ} (hc : 0<c) (ha : 0 ≤ a) (hsq : c^2=1+a^2)
    (z : ℝ) : conditionalTail c a z = F a z := by
  let g (x : ℝ) := conditionalTail c a x - F a x
  have deriv0 (x : ℝ) : HasDerivAt g 0 x := by
    simpa only [g, Pi.sub_def, sub_self] using (conditional_derivative hc a x hsq).sub (threshold_derivative a x)
  have eq (x : ℝ) := is_const_of_deriv_eq_zero (fun y => (deriv0 y).differentiableAt)
    (fun y => (deriv0 y).deriv) x z
  have lim : Tendsto g atTop (𝓝 0) := by simpa [g] using (conditional_limit hc a).sub (angular_limit ha)
  have lim' : Tendsto g atTop (𝓝 (g z)) := tendsto_const_nhds.congr (fun x => (eq x).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique lim' lim)

/-- The interval certificate evaluates the probability of the simultaneous Gaussian
thresholds exactly, for every positive overlap up to and including one. -/
theorem joint_eq_overlap {b : ℝ} (hb : 0<b) (h1 : b≤1) (z : ℝ) :
    ((halfVarianceNormal.prod halfVarianceNormal) (jointEvent b z)).toReal = overlap b z := by
  have asp : aspect b = √(1-b)/√b := sqrt_div (sub_nonneg.mpr h1) _
  have eq (t : ℝ) : (z+√(1-b)*|t|)/√b = (√b)⁻¹*z+aspect b*|t| := by
    rw [asp]; ring
  rw [joint_probability hb]; simp_rw [eq]
  apply conditional_eq_angular (inv_pos.mpr (sqrt_pos.mpr hb)) (sqrt_nonneg _)
  rw [inv_pow, sq_sqrt hb.le, sq_sqrt (div_nonneg (sub_nonneg.mpr h1) hb.le)]
  field_simp [hb.ne']
  ring

#print axioms conditional_eq_angular
#print axioms joint_eq_overlap
end FriendlyGaussian

import BSDQuadraticSpline
import BSDLogSplineMoment

/-! Integrate the signed endpoint remainder of the quadratic certificate. -/
namespace BSDQuadraticSplineMoment
open BSDLogSplineCertificate BSDLogSplineMoment BSDSecondIntegral MeasureTheory Set

private noncomputable def ramp (k M t : ℝ) := Real.exp (-k*t)*max 0 (t/M-1)

private theorem integrable_ramp {k M : ℝ} (hk : 0<k) (hm : 1≤M) :
    IntegrableOn (ramp k M) (Ioi 1) := by
  apply (OMACM2.cm2Ia_integrableOn_major hk).mono' (by unfold ramp; fun_prop)
  rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
  have t1 : 1≤t := le_of_lt ht
  rw [Real.norm_of_nonneg (show 0≤ramp k M t from mul_nonneg (Real.exp_pos _).le (le_max_left _ _))]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact max_le (sub_nonneg.mpr t1) (sub_le_sub_right (div_le_self (by linarith) hm) _)

private theorem ramp_integral {k M : ℝ} (hk : 0<k) (hm : 1≤M) :
    (∫ t in Ioi (1:ℝ), ramp k M t) = Real.exp (-(k*M))/(M*k^2) := by
  have mp : 0<M := by linarith
  let g := fun t : ℝ ↦ Real.exp (-k*t)*(t/M-1)
  have iden : (∫ t in Ioi (1:ℝ), ramp k M t) = ∫ t in Ioi (1:ℝ), (Ioi M).indicator g t := by
    apply setIntegral_congr_fun measurableSet_Ioi; intro t _
    by_cases h : M<t
    · rw [indicator_of_mem (show t∈Ioi M from h)]
      exact congrArg _ (max_eq_right (sub_nonneg.mpr ((one_le_div mp).mpr h.le)))
    · rw [indicator_of_notMem (show t∉Ioi M from h)]
      simp [ramp,max_eq_left (sub_nonpos.mpr ((div_le_one mp).mpr (le_of_not_gt h)))]
  rw [iden,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hm)]
  have eq := integral_comp_mul_left_Ioi' g 1 mp
  have val (t : ℝ) : g (M*t)=Real.exp (-(k*M)*t)*(t-1) := by
    dsimp [g]; rw [mul_div_cancel_left₀ _ mp.ne']; ring_nf
  simp only [val,smul_eq_mul,mul_one,OMACM2.cm2Ia_integral_major (mul_pos hk mp)] at eq
  rw [←eq]; field_simp

theorem finite_lower {P L : ℕ} (hp : 0<P) (a : ℕ → ℤ) (N : ℕ)
    (hv : (BSDQuadraticSpline.run P a N).valid)
    (cost : let r := BSDQuadraticSpline.run P a N
            2*max 0 (-r.linear)+max 0 (-r.mass) ≤ (P:ℤ)*L) {k : ℝ} (hk : 0<k) :
    -(L:ℝ)*(Real.exp (-(k*(N+1)))/((N+1)*k^2)) ≤
       ∑ j ∈ Finset.range N, (a j:ℝ)*J (k*(j+1:ℝ)) := by
  have hm : (1:ℝ)≤N+1 := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have mp : (0:ℝ)<N+1 := by positivity
  rw [←ramp_integral hk hm,←integral_const_mul,←profile_integral a N hk]
  apply setIntegral_mono_on ((integrable_ramp hk hm).const_mul _) (profile_integrable a N hk) measurableSet_Ioi
  intro t ht
  have tpos : 0<t := lt_trans zero_lt_one ht
  unfold ramp
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rcases le_total t ((N:ℝ)+1) with h|h
  · rw [max_eq_left (sub_nonpos.mpr ((div_le_one mp).mpr h)),mul_zero]
    exact BSDQuadraticSpline.before hp a N hv _ (Real.log_le_log tpos h)
  · rw [max_eq_right (sub_nonneg.mpr ((one_le_div mp).mpr h))]
    exact BSDQuadraticSpline.beyond hp a N hv cost h

theorem prefix_bound {P N L : ℕ} (hp : 0<P) (hn : 0<N) (a : ℕ → ℤ)
    (hv : (BSDQuadraticSpline.run P (adjusted a) N).valid)
    (cost : let r := BSDQuadraticSpline.run P (adjusted a) N
            2*max 0 (-r.linear)+max 0 (-r.mass) ≤ (P:ℤ)*L) {k : ℝ} (hk : 0<k) :
    J k - L*(Real.exp (-(k*(N+1)))/((N+1)*k^2)) ≤
       8*∑ j ∈ Finset.range N, (a (j+1):ℝ)*J (k*(j+1:ℝ)) := by
  have h := finite_lower hp (adjusted a) N hv cost hk
  have ident (j : ℕ) : (adjusted a j:ℝ)*J (k*(j+1:ℝ)) =
      8*((a (j+1):ℝ)*J (k*(j+1:ℝ))) - (if j=0 then J k else 0) := by
    by_cases e : j=0 <;> simp [adjusted,e] <;> ring
  simp only [ident,Finset.sum_sub_distrib,←Finset.mul_sum] at h
  simp [Finset.mem_range.mpr hn] at h
  linarith

end BSDQuadraticSplineMoment

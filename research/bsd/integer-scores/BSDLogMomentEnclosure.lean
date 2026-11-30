import BSDPairedThetaSeries
import BSDPairedMoments
import BSDGeometricEnclosure

/-! Geometric error bounds for every logarithmic moment of a theta series with linearly bounded coefficients. -/
namespace BSDLogMomentEnclosure
open BSDMordellPrior BSDEisensteinPoisson BSDPairedThetaSeries BSDPairedMoments
open MeasureTheory Set Real
noncomputable section

def kernel (r : ℕ) (x : ℝ) := ∫ t in Ioi (1:ℝ), Real.exp (-x*t)*(Real.log t)^r
def major (r : ℕ) (x t : ℝ) := (r.factorial:ℝ)*(Real.exp (-x*t)*(t-1)+Real.exp (-x*t))

private theorem major_integrable (r : ℕ) {x : ℝ} (hx : 0<x) :
    IntegrableOn (major r x) (Ioi 1) :=
  ((OMACM2.cm2Ia_integrableOn_major hx).add (exp_neg_integrableOn_Ioi 1 hx)).const_mul _

theorem term_le_major (r : ℕ) (x : ℝ) {t : ℝ} (ht : 1<t) :
    |Real.exp (-x*t)*(Real.log t)^r| ≤ major r x t := by
  have hlog := Real.log_nonneg ht.le
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hlog r))]
  have h := Real.pow_div_factorial_le_exp (Real.log t) hlog r
  rw [Real.exp_log (by linarith),div_le_iff₀ (by positivity)] at h
  calc _ ≤ Real.exp (-x*t)*(t*(r.factorial:ℝ)) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
       _ = _ := by unfold major; ring

theorem integrable (r : ℕ) {x : ℝ} (hx : 0<x) :
    IntegrableOn (fun t ↦ Real.exp (-x*t)*(Real.log t)^r) (Ioi 1) := by
  refine Integrable.mono' (major_integrable r hx) (by fun_prop) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Filter.Eventually.of_forall fun t ht ↦ by simpa [Real.norm_eq_abs] using term_le_major r x ht

theorem kernel_nonneg (r : ℕ) (x : ℝ) : 0≤kernel r x :=
  setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.log_nonneg ht.le) _)

theorem kernel_upper (r : ℕ) {x : ℝ} (hx : 0<x) :
    kernel r x ≤ r.factorial*(Real.exp (-x)/x^2+Real.exp (-x)/x) := by
  calc _ ≤ ∫ t in Ioi (1:ℝ), major r x t := setIntegral_mono_on
        (integrable r hx) (major_integrable r hx) measurableSet_Ioi
        (fun t ht ↦ (le_abs_self _).trans (term_le_major r x ht))
       _ = _ := by
          unfold major
          rw [integral_const_mul,integral_add (OMACM2.cm2Ia_integrableOn_major hx)
            (exp_neg_integrableOn_Ioi 1 hx),OMACM2.cm2Ia_integral_major hx]
          have hh := OMACM8.cm8HE_integral_exp (κ:=x) hx (n:=1) (by norm_num)
          have hz : (∫ t in Ioi (1:ℝ), Real.exp (-x*t)) = Real.exp (-x)/x := by simpa only [Nat.cast_one,mul_one] using hh
          rw [hz]

def constant (r : ℕ) (K κ : ℝ) := K*r.factorial*(1/κ^2+1/κ)
def term (r : ℕ) (c : ℕ → ℝ) (κ : ℝ) (n : ℕ) := c n*kernel r (κ*n)

theorem geometric {c : ℕ → ℝ} {K κ : ℝ} (hc : ∀ n : ℕ, |c n|≤K*n) (hk : 0<κ) (r n : ℕ) :
    |term r c κ n| ≤ constant r K κ * (Real.exp (-κ))^n := by
  have hK : 0≤K := by simpa using (abs_nonneg (c 1)).trans (hc 1)
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have h0 : c 0=0 := abs_nonpos_iff.mp (by simpa using hc 0)
    simp [term,h0,constant]; positivity
  have hnp : 0<(n:ℝ) := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hq : Real.exp (-(κ*(n:ℝ))) = (Real.exp (-κ))^n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [term,abs_mul,abs_of_nonneg (kernel_nonneg ..)]
  calc _ ≤ (K*n)*(r.factorial*(Real.exp (-(κ*n))/(κ*n)^2+Real.exp (-(κ*n))/(κ*n))) :=
         mul_le_mul (hc n) (kernel_upper r (mul_pos hk hnp)) (kernel_nonneg ..) (by positivity)
       _ = (K*r.factorial*(Real.exp (-κ))^n)*((1/κ^2)/(n:ℝ)+1/κ) := by
         rw [←hq]; field_simp
       _ ≤ (K*r.factorial*(Real.exp (-κ))^n)*(1/κ^2+1/κ) := by
         exact mul_le_mul_of_nonneg_left (add_le_add_left (div_le_self (by positivity) hn1) _) (by positivity)
       _ = _ := by unfold constant; ring

theorem expansion {c : ℕ → ℝ} (hc : LinearBound c) {κ : ℝ} (hk : 0<κ) (r : ℕ) :
    logMoment (theta c κ) r = ((∑' n, term r c κ n : ℝ):ℂ) := by
  obtain ⟨K,hc⟩ := hc
  have q0 : 0≤Real.exp (-κ) := (Real.exp_pos _).le
  have q1 : Real.exp (-κ)<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk)
  have hs : Summable (term r c κ) := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one q0 q1).mul_left (constant r K κ))
    (fun n ↦ by simpa only [Real.norm_eq_abs] using geometric hc hk r n)
  let f (m : ℕ) (t : ℝ) := c m*(Real.exp (-(κ*m)*t)*(Real.log t)^r)
  have hi (n : ℕ) : IntegrableOn (f n) (Ioi 1) := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · have h0 : c 0=0 := abs_nonpos_iff.mp (by simpa using hc 0)
      simp [f,h0]
    · exact (integrable r (mul_pos hk (by exact_mod_cast hn))).const_mul _
  have he (n : ℕ) : (∫ t in Ioi (1:ℝ), ‖f n t‖) = |term r c κ n| := by
    rw [term,abs_mul,abs_of_nonneg (kernel_nonneg ..),kernel,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp [f,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg ht.le)]
  have h := integral_tsum_of_summable_integral_norm hi (by simpa only [he] using hs.abs)
  have hfun (t : ℝ) : ∑' n, f n t = (Real.log t)^r*series c κ t := by
    unfold series; rw [←tsum_mul_left]
    apply tsum_congr; intro n; dsimp [f]; rw [neg_mul]; ring
  simp_rw [hfun] at h
  have hem (n : ℕ) : (∫ t in Ioi (1:ℝ), f n t) = term r c κ n :=
    integral_const_mul _ _
  rw [tsum_congr hem] at h
  unfold logMoment theta
  simp only [Complex.real_smul,←Complex.ofReal_mul,integral_complex_ofReal]
  exact congrArg (fun v : ℝ ↦ (v:ℂ)) h.symm

end
end BSDLogMomentEnclosure

import BSDSecondMellin

/-! Elementary lower and upper bounds for the log-squared kernel of the even
second Mellin moment. -/

namespace BSDSecondIntegral
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology

def J (a : ℝ) := ∫ t in Ioi (1:ℝ), Real.exp (-a*t)*(Real.log t)^2

theorem log_sq_le {t : ℝ} (ht : 1≤t) : (Real.log t)^2≤t-1 := by
  let x := Real.log t
  have hx : 0≤x := Real.log_nonneg ht
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at h
  norm_num at h
  have hex : Real.exp x=t := Real.exp_log (by linarith)
  rw [hex] at h
  change x^2≤t-1
  nlinarith [mul_nonneg hx (sq_nonneg (x-3/2))]

theorem integrable {a : ℝ} (ha : 0<a) : IntegrableOn (fun t : ℝ ↦ Real.exp (-a*t)*(Real.log t)^2) (Ioi 1) := by
  refine Integrable.mono' (OMACM2.cm2Ia_integrableOn_major ha) (by fun_prop) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (log_sq_le (le_of_lt ht)) (Real.exp_pos _).le

theorem upper {a : ℝ} (ha : 0<a) : J a≤Real.exp (-a)/a^2 := by
  rw [← OMACM2.cm2Ia_integral_major ha]
  exact setIntegral_mono_on (integrable ha) (OMACM2.cm2Ia_integrableOn_major ha) measurableSet_Ioi
    fun t ht ↦ mul_le_mul_of_nonneg_left (log_sq_le (le_of_lt ht)) (Real.exp_pos _).le

theorem nonneg (a : ℝ) : 0≤J a := integral_nonneg fun _ ↦ by positivity

theorem lower {a : ℝ} (ha : 0<a) : 9*Real.exp (-a)^21/a≤J a := by
  have hlog : 3≤Real.log 21 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have he : Real.exp 3=(Real.exp 1)^3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    calc
      _ ≤ (2.72:ℝ)^3 := by gcongr; linarith [Real.exp_one_lt_d9]
      _ ≤ _ := by norm_num
  have hb : Ioi (21:ℝ)⊆Ioi 1 := Ioi_subset_Ioi (by norm_num)
  calc
    _ = ∫ t in Ioi (21:ℝ), Real.exp (-a*t)*9 := by
      rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr ha),← Real.exp_nat_mul]
      push_cast; ring_nf
    _ ≤ ∫ t in Ioi (21:ℝ), Real.exp (-a*t)*(Real.log t)^2 := by
      apply setIntegral_mono_on ((exp_neg_integrableOn_Ioi 21 ha).mul_const _) ((integrable ha).mono_set hb) measurableSet_Ioi
      intro t ht; apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hh := hlog.trans (Real.log_le_log (by norm_num) (le_of_lt ht)); nlinarith
    _ ≤ J a := setIntegral_mono_set (integrable ha) (ae_of_all _ (fun t ↦ by positivity)) hb.eventuallyLE

theorem series {c : ℕ → ℝ} {κ : ℝ} (hk : 0<κ) (hb : ∀ m : ℕ, |c m|≤3*m) :
    Summable (fun m : ℕ ↦ c m*J (κ*m)) ∧
    (∫ t in Ioi (1:ℝ), (∑' m : ℕ, c m*Real.exp (-κ*m*t))*(Real.log t)^2)=
      ∑' m : ℕ, c m*J (κ*m) := by
  let q := Real.exp (-κ)
  have hq : q<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk)
  have hq0 : 0≤q := (Real.exp_pos _).le
  have hc0 := OMACM8.cm8HE_c_zero hb
  have hs : Summable (fun m : ℕ ↦ c m*J (κ*m)) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq).mul_left (3/κ^2))
    intro m; rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp [hc0]; positivity
    · have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
      have hmp : 0<(m:ℝ) := by positivity
      have hqpow : q^m=Real.exp (-(κ*m)) := by dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nonneg _)]
      calc
        _ ≤ (3*m)*(Real.exp (-(κ*m))/(κ*m)^2) := mul_le_mul (hb m) (upper (mul_pos hk hmp)) (nonneg _) (by positivity)
        _ ≤ _ := by rw [← hqpow]; field_simp; nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hq0 m) hmp.le) (sub_nonneg.mpr hmr)]
  refine ⟨hs,?_⟩
  let f (m : ℕ) (t : ℝ) := c m*(Real.exp (-(κ*m)*t)*(Real.log t)^2)
  have hint (m : ℕ) : IntegrableOn (f m) (Ioi 1) := by
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp [f,hc0]
    · exact (integrable (mul_pos hk (by exact_mod_cast hm))).const_mul _
  have he (m : ℕ) : (∫ t in Ioi (1:ℝ), ‖f m t‖)=|c m*J (κ*m)| := by
    rw [abs_mul,abs_of_nonneg (nonneg _),J,← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [f,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤Real.exp (-(κ*m)*t)),
        abs_of_nonneg (sq_nonneg (Real.log t))]
  have hsum := integral_tsum_of_summable_integral_norm hint (by simpa only [he] using hs.abs)
  have hval (t : ℝ) : (∑' m, f m t)=(∑' m : ℕ, c m*Real.exp (-κ*m*t))*(Real.log t)^2 := by
    rw [← tsum_mul_right]; apply tsum_congr; intro m; simp [f,neg_mul,mul_assoc]
  simp only [hval] at hsum
  rw [← hsum]; apply tsum_congr; intro m; exact integral_const_mul _ _

end
end BSDSecondIntegral

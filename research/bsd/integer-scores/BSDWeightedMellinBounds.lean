import BSDSteppedMellin

/-! Bounds for higher log moments from positive exponential steps and a common
majorant for the negative Fourier coefficients. -/
namespace BSDWeightedMellinBounds
open MeasureTheory Set Filter Real BSDSecondCertificate OMABL
open scoped Topology
noncomputable section

structure Weight where
  val : ℝ → ℝ
  measurable : Measurable val
  nonneg : ∀ t, 0≤val t
  bound : ∀ t, 1≤t → val t≤t-1

variable (W : Weight)

def J (a : ℝ) := ∫ t in Ioi (1:ℝ), Real.exp (-a*t)*W.val t

theorem integrable {a : ℝ} (ha : 0<a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a*t)*W.val t) (Ioi 1) := by
  refine Integrable.mono' (OMACM2.cm2Ia_integrableOn_major ha)
    ((by fun_prop : Measurable (fun t : ℝ ↦ Real.exp (-a*t))).mul W.measurable).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (W.nonneg t))]
  exact mul_le_mul_of_nonneg_left (W.bound t ht.le) (Real.exp_pos _).le

theorem upper {a : ℝ} (ha : 0<a) : J W a≤Real.exp (-a)/a^2 := by
  rw [← OMACM2.cm2Ia_integral_major ha]
  exact setIntegral_mono_on (integrable W ha) (OMACM2.cm2Ia_integrableOn_major ha) measurableSet_Ioi
    fun t ht ↦ mul_le_mul_of_nonneg_left (W.bound t ht.le) (Real.exp_pos _).le

theorem nonneg (a : ℝ) : 0≤J W a :=
  integral_nonneg (fun t ↦ mul_nonneg (Real.exp_pos _).le (W.nonneg t))

theorem series {c : ℕ → ℝ} {κ : ℝ} (hk : 0<κ) (hb : ∀ m : ℕ, |c m|≤3*m) :
    Summable (fun m : ℕ ↦ c m*J W (κ*m)) ∧
    (∫ t in Ioi (1:ℝ), (∑' m : ℕ, c m*Real.exp (-κ*m*t))*W.val t)=
      ∑' m : ℕ, c m*J W (κ*m) := by
  let q := Real.exp (-κ)
  have hq : q<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk)
  have hq0 : 0≤q := (Real.exp_pos _).le
  have hc0 := OMACM8.cm8HE_c_zero hb
  have hs : Summable (fun m : ℕ ↦ c m*J W (κ*m)) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq).mul_left (3/κ^2))
    intro m; rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp [hc0]; positivity
    · have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
      have hmp : 0<(m:ℝ) := by positivity
      have hqpow : q^m=Real.exp (-(κ*m)) := by dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nonneg W _)]
      calc
        _ ≤ (3*m)*(Real.exp (-(κ*m))/(κ*m)^2) := mul_le_mul (hb m) (upper W (mul_pos hk hmp)) (nonneg W _) (by positivity)
        _ ≤ _ := by rw [← hqpow]; field_simp; nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hq0 m) hmp.le) (sub_nonneg.mpr hmr)]
  refine ⟨hs,?_⟩
  let f (m : ℕ) (t : ℝ) := c m*(Real.exp (-(κ*m)*t)*W.val t)
  have hint (m : ℕ) : IntegrableOn (f m) (Ioi 1) := by
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp [f,hc0]
    · exact (integrable W (mul_pos hk (by exact_mod_cast hm))).const_mul _
  have he (m : ℕ) : (∫ t in Ioi (1:ℝ), ‖f m t‖)=|c m*J W (κ*m)| := by
    rw [abs_mul,abs_of_nonneg (nonneg W _),J,← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [f,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤Real.exp (-(κ*m)*t)),
        abs_of_nonneg (W.nonneg t)]
  have hsum := integral_tsum_of_summable_integral_norm hint (by simpa only [he] using hs.abs)
  have hval (t : ℝ) : (∑' m, f m t)=(∑' m : ℕ, c m*Real.exp (-κ*m*t))*W.val t := by
    rw [← tsum_mul_right]; apply tsum_congr; intro m; simp [f,neg_mul,mul_assoc]
  simp only [hval] at hsum
  rw [← hsum]; apply tsum_congr; intro m; exact integral_const_mul _ _

private def step (a : ℝ) (e : ℕ × ℝ) (t : ℝ) :=
  (Ioi (e.1:ℝ)).indicator (fun x ↦ Real.exp (-a*x)*e.2) t

private theorem step_integrable {a : ℝ} (ha : 0<a) (e : ℕ × ℝ) : Integrable (step a e) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr ((exp_neg_integrableOn_Ioi _ ha).mul_const _)

private theorem step_integral {a : ℝ} (ha : 0<a) (e : ℕ × ℝ) (hn : 1≤e.1) :
    (∫ t in Ioi (1:ℝ), step a e t)=e.2*(Real.exp (-a))^e.1/a := by
  have hs : Ioi (e.1:ℝ) ∩ Ioi 1=Ioi (e.1:ℝ) :=
    inter_eq_left.mpr (Ioi_subset_Ioi (by exact_mod_cast hn))
  unfold step
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,hs,
    integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr ha),←Real.exp_nat_mul]
  ring_nf

theorem steps {a : ℝ} (ha : 0<a) (s : Finset (ℕ × ℝ)) (hs : ∀ e∈s, 1≤e.1)
    (hle : ∀ t>1, (∑ e∈s, if (e.1:ℝ)<t then e.2 else 0)≤W.val t) :
    (∑ e∈s, e.2*(Real.exp (-a))^e.1)/a ≤ J W a := by
  classical
  rw [Finset.sum_div]
  calc
    _ = ∫ t in Ioi (1:ℝ), ∑ e∈s, step a e t := by
      rw [integral_finsetSum s fun e _ ↦ (step_integrable ha e).integrableOn]
      exact Finset.sum_congr rfl (fun e he ↦ (step_integral ha e (hs e he)).symm)
    _ ≤ _ := by
      apply setIntegral_mono_on (integrable_finsetSum s (fun e _ ↦ (step_integrable ha e).integrableOn))
        (integrable W ha) measurableSet_Ioi
      intro t ht
      have h := mul_le_mul_of_nonneg_left (hle t ht) (Real.exp_pos (-a*t)).le
      convert h using 1
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl
      intro e he; unfold step; simp only [Set.indicator_apply,Set.mem_Ioi]; split_ifs <;> simp

/-- Any finite collection of corrected Fourier terms bounds the full weighted integral
plus the loss majorant, since each corrected term is nonnegative. -/
theorem finite_lower {k : ℝ} (hk : 0<k) (a : ℕ → ℝ) (hb : ∀ m : ℕ, |a m|≤3*m)
    (s : Finset ℕ) :
    (∑ m∈s, (k^2*(a m*J W (k*m))+loss a (Real.exp (-k)) m)) ≤
      k^2*(∫ t in Ioi (1:ℝ), (∑' m : ℕ, a m*Real.exp (-k*m*t))*W.val t)+
      ∑' m, loss a (Real.exp (-k)) m := by
  let q := Real.exp (-k)
  have hq : 0≤q := (Real.exp_pos _).le
  have hq' : q<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk)
  have ha0 : a 0=0 := OMACM8.cm8HE_c_zero hb
  obtain ⟨hs,hint⟩ := series W hk hb
  have hL : Summable (loss a q) := Summable.of_nonneg_of_le (fun m ↦ by unfold loss; positivity)
    (loss_bound a hb hq) ((summable_geometric_of_lt_one hq hq').mul_left 3)
  let f (m : ℕ) := k^2*(a m*J W (k*m))+loss a q m
  have hsF : Summable f := (hs.mul_left (k^2)).add hL
  have hf (m : ℕ) : 0≤f m := by
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp [f,ha0,loss]
    · have hmp : 0<(m:ℝ) := by exact_mod_cast hm
      have hj := upper W (mul_pos hk hmp)
      have hpow : Real.exp (-(k*m))=q^m := by dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow] at hj
      by_cases h : 0≤a m
      · have hneg : -a m≤0 := by linarith
        simp only [f,loss,max_eq_left hneg,zero_mul,zero_div,add_zero]
        exact mul_nonneg (sq_nonneg _) (mul_nonneg h (nonneg W _))
      · have hn : 0≤ -a m := by linarith
        simp only [f,loss,max_eq_right hn]
        have h1 := (le_div_iff₀ (sq_pos_of_pos (mul_pos hk hmp))).mp hj
        rw [add_comm,← neg_le_iff_add_nonneg,le_div_iff₀ (sq_pos_of_pos hmp)]
        nlinarith [mul_nonneg hn (sub_nonneg.mpr h1)]
  have hall : (∑' m, f m)=k^2*(∫ t in Ioi (1:ℝ), (∑' m : ℕ, a m*Real.exp (-k*m*t))*W.val t)+∑' m, loss a q m := by
    rw [show (∑' m, f m)=(∑' m : ℕ, k^2*(a m*J W (k*m)))+∑' m, loss a q m from
      (hs.mul_left _).tsum_add hL,tsum_mul_left,← hint]
  rw [←hall]
  exact hsF.sum_le_tsum s (fun m _ ↦ hf m)

theorem positive {k : ℝ} (hk : 0<k) (a : ℕ → ℝ) (hb : ∀ m : ℕ, |a m|≤3*m) (ha1 : a 1=1)
    {h : ℝ} (hlow : h/k≤J W k)
    (hneg : (∑' m, loss a (Real.exp (-k)) m)<k*h) :
    0 < ∫ t in Ioi (1:ℝ), (∑' m : ℕ, a m*Real.exp (-k*m*t))*W.val t := by
  let q := Real.exp (-k)
  have hsum := finite_lower W hk a hb {1}
  simp only [Finset.sum_singleton,ha1,Nat.cast_one,mul_one,one_mul] at hsum
  have hloss : loss a (Real.exp (-k)) 1=0 := by simp [loss,ha1]
  rw [hloss,add_zero] at hsum
  have hle : k*h≤k^2*J W k := by
    have H := (div_le_iff₀ hk).mp hlow
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr H)]
  change (∑' m, loss a q m)<k*h at hneg
  exact pos_of_mul_pos_right (by linarith : 0<k^2*(∫ t in Ioi (1:ℝ), (∑' m : ℕ, a m*Real.exp (-k*m*t))*W.val t)) (sq_nonneg _)

end
end BSDWeightedMellinBounds

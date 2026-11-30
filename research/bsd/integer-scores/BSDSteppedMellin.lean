import BSDSecondIntegral
import BSDSecondCertificate

/-! Lower bounds for the second Mellin moment from a step approximation to log squared. -/
namespace BSDSteppedMellin
noncomputable section
open MeasureTheory Set Real BSDSecondIntegral BSDPrimeAbel BSDSecondMellin BSDSecondCertificate OMABL

def weight (q : ℝ) := 9*q^21+7*q^55+9*q^149

private def step (a h v t : ℝ) := (Ioi h).indicator (fun x : ℝ ↦ Real.exp (-a*x)*v) t

private theorem step_integrable {a : ℝ} (ha : 0<a) (h v : ℝ) :
    Integrable (step a h v) := (integrable_indicator_iff measurableSet_Ioi).mpr
      ((exp_neg_integrableOn_Ioi h ha).mul_const v)

private theorem step_integral {a : ℝ} (ha : 0<a) (n : ℕ) (hn : 1≤n) (v : ℝ) :
    (∫ t in Ioi (1:ℝ), step a n v t)=v*(Real.exp (-a))^n/a := by
  have hs : Ioi (n:ℝ) ∩ Ioi 1=Ioi (n:ℝ) :=
    inter_eq_left.mpr (Ioi_subset_Ioi (by exact_mod_cast hn))
  unfold step
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,hs,
    integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr ha),←Real.exp_nat_mul]
  ring_nf

private theorem log_bound (m n : ℕ) (hn : 0<n) (hb : (2.72:ℝ)^m≤n) :
    (m:ℝ)≤Real.log n := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast hn)]
  rw [show (m:ℝ)=(m:ℝ)*1 by ring,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1≤2.72) m).trans hb

theorem kernel_lower {a : ℝ} (ha : 0<a) : weight (Real.exp (-a))/a ≤ J a := by
  let S := fun t ↦ step a 21 9 t+step a 55 7 t+step a 149 9 t
  have hI (n v : ℝ) : IntegrableOn (step a n v) (Ioi 1) := (step_integrable ha n v).integrableOn
  have hint : (∫ t in Ioi (1:ℝ), S t)=weight (Real.exp (-a))/a := by
    unfold S
    have h12 : IntegrableOn (fun t ↦ step a 21 9 t+step a 55 7 t) (Ioi 1) := (hI 21 9).add (hI 55 7)
    rw [integral_add h12 (hI 149 9),integral_add (hI 21 9) (hI 55 7)]
    have h1 := step_integral ha 21 (by decide) 9
    have h2 := step_integral ha 55 (by decide) 7
    have h3 := step_integral ha 149 (by decide) 9
    norm_num only [Nat.cast_ofNat] at h1 h2 h3
    rw [h1,h2,h3]
    unfold weight; ring
  rw [←hint]
  apply setIntegral_mono_on (((hI 21 9).add (hI 55 7)).add (hI 149 9)) (integrable ha) measurableSet_Ioi
  intro t ht
  have hlog (m n : ℕ) (hn : 0<n) (he : (2.72:ℝ)^m≤n) (htn : (n:ℝ)<t) : (m:ℝ)≤Real.log t :=
    (log_bound m n hn he).trans (Real.log_le_log (by exact_mod_cast hn) htn.le)
  change S t ≤ Real.exp (-a*t)*(Real.log t)^2
  simp only [S,step,Set.indicator_apply,Set.mem_Ioi]
  by_cases h149 : 149<t
  · have h55 : 55<t := by linarith
    have h21 : 21<t := by linarith
    simp only [h149,h55,h21,if_true]
    rw [show Real.exp (-a*t)*9+Real.exp (-a*t)*7+Real.exp (-a*t)*9=Real.exp (-a*t)*25 by ring]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have h := hlog 5 149 (by decide) (by norm_num) (by exact_mod_cast h149)
    norm_num at h; nlinarith
  · by_cases h55 : 55<t
    · have h21 : 21<t := by linarith
      simp only [h149,h55,h21,if_true,if_false,add_zero]
      rw [show Real.exp (-a*t)*9+Real.exp (-a*t)*7=Real.exp (-a*t)*16 by ring]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have h := hlog 4 55 (by decide) (by norm_num) (by exact_mod_cast h55)
      norm_num at h; nlinarith
    · by_cases h21 : 21<t
      · simp only [h149,h55,h21,if_true,if_false,add_zero]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have h := hlog 3 21 (by decide) (by norm_num) (by exact_mod_cast h21)
        norm_num at h; nlinarith
      · simp only [h149,h55,h21,if_false,add_zero]; positivity

theorem moment_positive {N : ℕ} (hN : 0<N)
    (hneg : (∑' m, loss (leadB_tw N) (Real.exp (-(scale N))) m) <
      scale N*weight (Real.exp (-(scale N)))) : 0 < moment N := by
  let k := scale N
  let q := Real.exp (-k)
  have hN0 : 0<(N:ℝ) := by exact_mod_cast hN
  have hk : 0<k := by dsimp [k,scale]; positivity
  have hq : 0≤q := (Real.exp_pos _).le
  have hq' : q<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk)
  let a := leadB_tw N
  have hb := leadB_tw_bound N
  have ha0 : a 0=0 := OMACM8.cm8HE_c_zero hb
  have ha1 : a 1=1 := by
    simp [a,leadB_tw,OMATW.twCoeff,OMATW.tw4A2_baseCoeff_one,OMACM8.cmTw_one]
  obtain ⟨hs,hint⟩ := series hk hb
  have hL : Summable (loss a q) := Summable.of_nonneg_of_le (fun m ↦ by unfold loss; positivity)
    (loss_bound a hb hq) ((summable_geometric_of_lt_one hq hq').mul_left 3)
  let f (m : ℕ) := k^2*(a m*J (k*m))+loss a q m
  have hsF : Summable f := (hs.mul_left (k^2)).add hL
  have hf (m : ℕ) : 0≤f m := by
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp [f,ha0,loss]
    · have hmp : 0<(m:ℝ) := by exact_mod_cast hm
      have hj := upper (mul_pos hk hmp)
      have hpow : Real.exp (-(k*m))=q^m := by dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow] at hj
      by_cases h : 0≤a m
      · have hneg : -a m≤0 := by linarith
        simp only [f,loss,max_eq_left hneg,zero_mul,zero_div,add_zero]
        exact mul_nonneg (sq_nonneg _) (mul_nonneg h (nonneg _))
      · have hn : 0≤ -a m := by linarith
        simp only [f,loss,max_eq_right hn]
        have h1 := (le_div_iff₀ (sq_pos_of_pos (mul_pos hk hmp))).mp hj
        rw [add_comm,← neg_le_iff_add_nonneg,le_div_iff₀ (sq_pos_of_pos hmp)]
        nlinarith [mul_nonneg hn (sub_nonneg.mpr h1)]
  have hsum : f 1 ≤ ∑' m, f m := hsF.le_tsum 1 (fun m _ ↦ hf m)
  have h1 : f 1 = k^2*J k := by simp [f,loss,ha1]
  have hall : (∑' m, f m)=k^2*moment N+∑' m, loss a q m := by
    rw [show (∑' m, f m)=(∑' m : ℕ, k^2*(a m*J (k*m)))+∑' m, loss a q m from
      (hs.mul_left _).tsum_add hL,tsum_mul_left,← hint]
    rfl
  rw [h1,hall] at hsum
  have hlow : weight q/k ≤ J k := kernel_lower hk
  have hle : k*weight q≤k^2*J k := by
    have H := (div_le_iff₀ hk).mp hlow
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr H)]
  change (∑' m, loss a q m)<k*weight q at hneg
  exact pos_of_mul_pos_right (by linarith : 0<k^2*moment N) (sq_nonneg _)

end
end BSDSteppedMellin

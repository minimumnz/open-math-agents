import BSDFourierEnvelope
import Mathlib.Analysis.Complex.Schwarz

/-! A uniform disk bound for the completed weight-two series and a multiplicity
estimate obtained by applying Schwarz's lemma at a fixed positive argument. -/
namespace BSDMellinDisk
open BSDSignedMellinModel BSDFourierEnvelope BSDMellinVariation
open MeasureTheory Set Complex Filter Metric Asymptotics
open scoped Topology
noncomputable section

theorem disk_bound {p : ℕ} (K : Kernel p) {B : ℝ}
    (hb : ∀ t : ℝ, 0<t → |K.theta t| ≤ B/t^10)
    {s : ℂ} (hs : ‖s-1‖≤8) : ‖K.completed s‖ ≤ 2*B := by
  let f (t : ℝ) : ℂ := (t:ℂ)^(s-1) * (K.theta t:ℂ)
  have hh (t : ℝ) (ht : 0<t) : ‖f t‖=t^(s-1).re*|K.theta t| := by
    simp only [f,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.norm_real,Real.norm_eq_abs]
  have hre := (Complex.abs_re_le_norm (s-1)).trans hs
  have hc : ContinuousOn f (Ioi 0) := ContinuousOn.mul
    (fun t ht ↦ (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))).continuousWithinAt)
    (Complex.continuous_ofReal.comp_continuousOn K.continuousOn)
  have low (t : ℝ) (ht : t∈Ioc (0:ℝ) 1) : ‖f t‖≤B := by
    have ht0 := ht.1
    have hi := hb (1/t) (by positivity)
    rw [K.inversion t ht0,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (sq_nonneg _)] at hi
    have hb' : |K.theta t|≤B*t^8 := by
      rw [one_div,inv_pow,div_inv_eq_mul] at hi
      apply (le_of_mul_le_mul_left _ (sq_pos_of_pos ht0))
      calc t^2*|K.theta t| ≤ B*t^10 := hi
           _ = t^2*(B*t^8) := by ring
    rw [hh t ht0]
    calc
      _ ≤ t^(-8:ℝ)*(B*t^8) := mul_le_mul
        (Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (abs_le.mp hre).1) hb' (abs_nonneg _) (by positivity)
      _ = B := by rw [Real.rpow_neg ht0.le]; norm_num; field_simp
  have high (t : ℝ) (ht : t∈Ioi (1:ℝ)) : ‖f t‖ ≤ B*t^(-2:ℝ) := by
    have ht1 : 1<t := ht
    have ht0 : 0<t := by linarith
    rw [hh t ht0]
    calc
      _ ≤ t^(8:ℝ)*(B/t^10) := mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le ht1.le (abs_le.mp hre).2) (hb t ht0) (abs_nonneg _) (by positivity)
      _ = _ := by rw [Real.rpow_neg ht0.le]; norm_num; field_simp
  have hi0 : IntegrableOn (fun _ : ℝ ↦ B) (Ioc 0 1) := by simp
  have hi1 : IntegrableOn (fun t : ℝ ↦ B*t^(-2:ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul B
  have a0 : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), ‖f t‖≤B := (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ low)
  have a1 : ∀ᵐ t ∂volume.restrict (Ioi (1:ℝ)), ‖f t‖≤B*t^(-2:ℝ) := (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ high)
  have hf0 : IntegrableOn f (Ioc 0 1) := hi0.mono' ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) a0
  have hf1 : IntegrableOn f (Ioi 1) := hi1.mono' ((hc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) a1
  have I0 := norm_integral_le_of_norm_le hi0 a0
  have I1 := norm_integral_le_of_norm_le hi1 a1
  simp only [setIntegral_const,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_smul] at I0
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)] at I1
  norm_num at I1
  change ‖∫ t in Ioi (0:ℝ), f t‖ ≤ _
  have hdis : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := disjoint_left.mpr (fun _ ht ht' ↦ (not_lt_of_ge ht.2) ht')
  rw [←Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),setIntegral_union hdis measurableSet_Ioi hf0 hf1]
  exact (norm_add_le _ _).trans (by linarith)

theorem schwarz_order {F : ℂ → ℂ} (hF : Differentiable ℂ F) {k : ℕ}
    (hk : analyticOrderAt F 1=k) {B : ℝ} (hB : ∀ z : ℂ, ‖z-1‖≤8 → ‖F z‖≤B) :
    (2:ℝ)^k * ‖F 5‖ ≤ B := by
  have hnorm : ‖(5:ℂ)-1‖=4 := by norm_num
  cases k with
  | zero => simpa using hB 5 (by rw [hnorm]; norm_num)
  | succ n =>
    obtain ⟨g,hg,_,heq⟩ := (hF.analyticAt 1).analyticOrderAt_eq_natCast.mp hk
    have hf : F 1=0 := by simpa using heq.self_of_nhds
    have hgB : g =O[𝓝 (1:ℂ)] (fun _ ↦ (1:ℂ)) := hg.continuousAt.isBigO_one ℂ
    have hO : F =O[𝓝 (1:ℂ)] (fun z ↦ ‖z-1‖^(n+1)) := by
      have h := (isBigO_refl (fun z : ℂ ↦ (z-1)^(n+1)) (𝓝 1)).mul hgB
      simp only [mul_one] at h
      have he : (fun z : ℂ ↦ (z-1)^(n+1)*g z) =ᶠ[𝓝 1] F := by
        filter_upwards [heq] with z hz; exact hz.symm
      apply (h.congr' he (EventuallyEq.rfl)).trans
      exact isBigO_of_le _ (fun z ↦ by rw [norm_pow,Real.norm_eq_abs,abs_of_nonneg (by positivity)])
    have hsmall := hO.trans_isLittleO (isLittleO_pow_sub_pow_sub (1:ℂ) (Nat.lt_succ_self n))
    have hS := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (c:=(1:ℂ)) (z:=5)
      (R₁:=8) (R₂:=B) hF.differentiableOn
      (fun z hz ↦ by rw [Metric.mem_closedBall,dist_eq_norm_sub,hf,sub_zero]; exact hB z (mem_ball_iff_norm.mp hz).le)
      (by simpa only [hf,sub_zero] using hsmall)
      (by rw [mem_ball_iff_norm,hnorm]; norm_num)
    rw [dist_eq_norm_sub,hf,sub_zero,dist_eq_norm_sub,hnorm] at hS
    rw [show (4:ℝ)/8=2⁻¹ by norm_num,inv_pow,←div_eq_mul_inv] at hS
    simpa only [mul_comm] using (le_div_iff₀ (by positivity)).mp hS

end
end BSDMellinDisk

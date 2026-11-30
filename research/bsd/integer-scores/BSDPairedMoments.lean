import BSDSharedTail

/-! Central Mellin derivatives for a weight-two pair with possibly different dual kernels. -/
namespace BSDPairedMoments
open Real Complex MeasureTheory Set Filter Asymptotics Topology
noncomputable section

def logMoment (F : ℝ → ℂ) (n : ℕ) := ∫ t in Ioi (1:ℝ), (Real.log t)^n • F t

private theorem integrable {P : WeakFEPair ℂ} (hP : IsStrongFEPair P) (n : ℕ) :
    IntegrableOn (fun t ↦ (Real.log t)^n • P.f t) (Ioi 0) := by
  have loc := P.hf_int.continuousOn_smul isOpen_Ioi.isLocallyClosed
    ((Real.continuousOn_log.mono (subset_compl_singleton_iff.mpr self_notMem_Ioi)).pow n)
  have top : (fun t ↦ (Real.log t)^n • P.f t) =O[atTop] fun t : ℝ ↦ t^(-(2:ℝ)) := by
    have hh : (fun t : ℝ ↦ Real.log t ^ n) =O[atTop] (fun t : ℝ ↦ t^(1:ℝ)) := by
      simp only [Real.rpow_one]
      change _ =O[atTop] (id : ℝ → ℝ)
      exact (Real.isLittleO_pow_log_id_atTop (n:=n)).isBigO
    refine (hh.smul (hP.hf_top (-3))).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [smul_eq_mul, ←Real.rpow_add hx]; norm_num
  have zero : (fun t ↦ (Real.log t)^n • P.f t) =O[𝓝[>] 0] fun t : ℝ ↦ t^(0:ℝ) := by
    have hh : (fun t : ℝ ↦ Real.log t ^ n) =O[𝓝[>] 0] (fun t : ℝ ↦ t^(-1:ℝ)) := by
      rw [← isBigO_norm_left]
      simpa only [Real.norm_eq_abs, abs_pow, Real.rpow_natCast] using
        (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n:ℝ) (by norm_num : (-1:ℝ)<0)).isBigO
    refine (hh.smul (hP.hf_zero 1)).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    rw [smul_eq_mul,←Real.rpow_add (show 0<x from hx)]; norm_num
  have h := mellinConvergent_of_isBigO_rpow (s:=(1:ℂ)) (a:=(2:ℝ)) (b:=0) loc top
    (by norm_num) (by simpa using zero) (by norm_num)
  simpa [MellinConvergent] using h

/-- Inverting the lower half contributes the dual logarithmic moment, with a sign for each derivative. -/
theorem folded {P : WeakFEPair ℂ} (hP : IsStrongFEPair P) (hk : P.k=2) (n : ℕ) :
    iteratedDeriv n P.Λ 1 = logMoment P.f n + (P.ε*(-1:ℂ)^n)*logMoment P.g n := by
  let F (t : ℝ) := Real.log t^n • P.f t
  let G (t : ℝ) := Real.log t^n • P.g t
  let J := Ioc (0:ℝ) 1
  have hi : IntegrableOn F (Ioi 0) := integrable hP n
  have hlo : (∫ t in J, F t) = (P.ε*(-1:ℂ)^n)*∫ t in Ioi (1:ℝ), G t := by
    have hh := integral_comp_rpow_Ioi (J.indicator F) (p:=-1) (by norm_num)
    have hlow : (∫ t in Ioi (0:ℝ), J.indicator F t) = ∫ t in J, F t := by
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
    rw [←hlow, ←hh]
    have he : (∫ t in Ioi (0:ℝ), (|(-1:ℝ)| * t^((-1:ℝ)-1)) • J.indicator F (t^(-1:ℝ))) =
        ∫ t in Ioi (0:ℝ), (Ici (1:ℝ)).indicator (fun z ↦ (P.ε*(-1:ℂ)^n)*G z) t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have h0 : 0<t := ht
      have htC : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr h0.ne'
      have hinv : t⁻¹ ∈ J ↔ 1 ≤ t := by
        change 0<t⁻¹ ∧ t⁻¹≤1 ↔ 1≤t
        rw [and_iff_right (inv_pos.mpr h0), inv_le_one₀ h0]
      change (|(-1:ℝ)| * t^((-1:ℝ)-1)) • J.indicator F (t^(-1:ℝ)) = _
      rw [Real.rpow_neg_one, show ((-1:ℝ)-1) = -(2:ℝ) by norm_num, Real.rpow_neg h0.le,
        Real.rpow_two, abs_neg, abs_one, one_mul]
      by_cases h : t ∈ Ici (1:ℝ)
      · rw [indicator_of_mem (hinv.mpr h), indicator_of_mem h]
        have hf := P.h_feq t ht
        rw [hk,one_div,Real.rpow_two] at hf
        dsimp [F,G]
        rw [Real.log_inv,hf]
        simp only [smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_pow,
          Complex.ofReal_neg]
        rw [show (-(Real.log t:ℂ))^n = (-1:ℂ)^n*(Real.log t:ℂ)^n by rw [←mul_pow,neg_one_mul]]
        field_simp
      · rw [indicator_of_notMem (hinv.not.mpr h),indicator_of_notMem h,smul_zero]
    rw [he, setIntegral_indicator measurableSet_Ici,inter_eq_right.mpr (Ici_subset_Ioi.mpr zero_lt_one),
      integral_Ici_eq_integral_Ioi, integral_const_mul]
  rw [BSDSharedTail.central_derivative_eq_logMoment hP, ← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
      (hi.mono_set (Ioi_subset_Ioi zero_le_one))]
  change (∫ t in J, F t) + logMoment P.f n = _
  rw [hlo,add_comm]; rfl

end
end BSDPairedMoments

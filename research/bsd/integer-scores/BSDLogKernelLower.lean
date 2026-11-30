import BSDFermatFirstMomentBound

/-! An exponential lower bound for the half-Mellin kernel at the first derivative. -/
namespace BSDLogKernelLower
open MeasureTheory Set BSDWeightedMellinBounds BSDFermatFirstMomentBound

theorem log_lower {t : ℝ} (ht : 1 ≤ t) : 1 - Real.exp (1-t) ≤ Real.log t := by
  let f := fun u : ℝ ↦ Real.log u + Real.exp (1-u)
  have der {u : ℝ} (hu : 1 ≤ u) : HasDerivAt f (u⁻¹ - Real.exp (1-u)) u := by
    have h := (Real.hasDerivAt_log (by linarith : u ≠ 0)).add (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).exp)
    simpa [f,Pi.add_def,sub_eq_add_neg] using h
  have mono : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro u hu; exact (der hu).continuousAt.continuousWithinAt
    · intro u hu; exact (der (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have h : 1 ≤ u := interior_subset hu
      rw [(der h).deriv,sub_nonneg,show 1-u= -(u-1) by ring,Real.exp_neg]
      apply inv_anti₀ (by linarith : 0<u)
      linarith [Real.add_one_le_exp (u-1)]
  have h := mono (show 1∈Ici (1:ℝ) from Set.mem_Ici.mpr le_rfl) ht ht
  simp [f] at h; linarith

theorem lower {a : ℝ} (ha : 0 < a) :
    Real.exp (-a)/(a*(a+1)) ≤ J W a := by
  let f := fun t : ℝ ↦ Real.exp (-a*t)
  let g := fun t : ℝ ↦ Real.exp 1 * Real.exp (-(a+1)*t)
  have hf : IntegrableOn f (Ioi 1) := exp_neg_integrableOn_Ioi 1 ha
  have hg : IntegrableOn g (Ioi 1) := (exp_neg_integrableOn_Ioi 1 (by linarith : 0<a+1)).const_mul _
  have val : (∫ t in Ioi (1:ℝ), f t - g t) = Real.exp (-a)/(a*(a+1)) := by
    rw [integral_sub hf hg]; dsimp [f,g]
    rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr ha),
      integral_exp_mul_Ioi (by linarith : -(a+1)<0)]
    simp only [mul_one]
    have h : Real.exp 1 * Real.exp (-(a+1)) = Real.exp (-a) := by
      rw [←Real.exp_add]; congr 1; ring
    field_simp; linear_combination -a*h
  rw [←val]
  apply setIntegral_mono_on (hf.sub hg) (integrable W ha) measurableSet_Ioi
  intro t ht
  have h := mul_le_mul_of_nonneg_left (log_lower ht.le) (Real.exp_pos (-a*t)).le
  have e : Real.exp (-a*t)*Real.exp (1-t)=Real.exp 1*Real.exp (-(a+1)*t) := by
    rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
  change _ ≤ Real.exp (-a*t)*max 0 (Real.log t)
  rw [max_eq_right (Real.log_nonneg ht.le)]
  dsimp [f,g]; rw [mul_sub,mul_one,e] at h; exact h

end BSDLogKernelLower

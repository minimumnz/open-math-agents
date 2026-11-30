import Gaussian

namespace FriendlyGaussian
open Real MeasureTheory Set ProbabilityTheory

noncomputable abbrev halfVarianceNormal := gaussianReal 0 (1/2)

/-- Simultaneously passing the two correlated thresholds in independent coordinates
of variance one half. The first coordinate carries the sign change. -/
def jointEvent (b z : ℝ) : Set (ℝ × ℝ) :=
  {p | z ≤ √b * p.2 + √(1-b) * p.1 ∧ z ≤ √b * p.2 - √(1-b) * p.1}

theorem joint_probability {b : ℝ} (hb : 0 < b) (z : ℝ) :
    ((halfVarianceNormal.prod halfVarianceNormal) (jointEvent b z)).toReal =
      ∫ t, Q ((z + √(1-b) * |t|) / √b) ∂halfVarianceNormal := by
  have hs : MeasurableSet (jointEvent b z) := by
    exact (measurableSet_le (f := fun _ : ℝ × ℝ => z)
      (g := fun p => √b * p.2 + √(1-b) * p.1) measurable_const (by fun_prop)).inter
      (measurableSet_le (f := fun _ : ℝ × ℝ => z)
      (g := fun p => √b * p.2 - √(1-b) * p.1) measurable_const (by fun_prop))
  have section_eq (t : ℝ) : Prod.mk t ⁻¹' jointEvent b z =
      Ici ((z + √(1-b) * |t|) / √b) := by
    ext x
    change (z ≤ √b * x + √(1-b)*t ∧ z ≤ √b*x - √(1-b)*t) ↔ _ / √b ≤ x
    rw [div_le_iff₀ (sqrt_pos.mpr hb)]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
      have := mul_nonneg (sqrt_nonneg (1-b)) h
      constructor <;> intro h' <;> first | obtain ⟨_, _⟩ := h'; nlinarith | constructor <;> nlinarith
    · rw [abs_of_nonpos h]
      have := mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg (1-b)) h
      constructor <;> intro h' <;> first | obtain ⟨_, _⟩ := h'; nlinarith | constructor <;> nlinarith
  rw [Measure.prod_apply hs, ← integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
    (ae_of_all _ (fun _ => measure_lt_top _ _))]
  have atomless : NullSingletonClass halfVarianceNormal :=
    nullSingletonClass_gaussianReal (by norm_num)
  simp_rw [section_eq, ← measure_congr (μ := halfVarianceNormal) Ioi_ae_eq_Ici, Q_probability]

theorem joint_density_integral {b : ℝ} (hb : 0 < b) (z : ℝ) :
    ((halfVarianceNormal.prod halfVarianceNormal) (jointEvent b z)).toReal =
      (∫ t : ℝ, exp (-t^2) * Q ((z + √(1-b) * |t|) / √b)) / √π := by
  rw [joint_probability hb, integral_gaussianReal_eq_integral_smul (by norm_num)]
  have pdf (t : ℝ) : gaussianPDFReal 0 (1/2) t = (√π)⁻¹ * exp (-t^2) := by
    norm_num [gaussianPDFReal, show (2:ℝ)*π*2⁻¹=π by ring] <;> field_simp
  simp_rw [pdf, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, div_eq_inv_mul]

#print axioms joint_probability
#print axioms joint_density_integral
end FriendlyGaussian

import BSDEisensteinMomentCertificate

/-! The rank-zero test uses only finite trigonometric and exponential sums. -/
namespace BSDEisensteinValueCertificate
open WeierstrassCurve WeierstrassCurve.Affine BSDEisensteinCentralModel BSDEisensteinMomentCertificate
open BSDPairedThetaSeries BSDGeometricEnclosure BSDMordellPrior
noncomputable section
variable {E : Affine ℚ} (V : Model E)

def summand (n : ℕ) : ℝ := coeff V 0 n*Real.exp (-V.κ*n)/n
def valueSum (H : ℕ) := ∑ n ∈ Finset.range H, summand V n
def valueError (H : ℕ) := error (bound V) (Real.exp (-V.κ)) H

private theorem term_bound (n : ℕ) : |summand V n| ≤ bound V*(Real.exp (-V.κ))^n := by
  have hB : 0≤bound V := by have := (abs_nonneg _).trans (coeff_bound V 0 1); simpa using this
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simpa [summand] using hB
  have hnr := Nat.cast_pos (α:=ℝ).mpr hn
  have hpow : Real.exp (-V.κ*n) = (Real.exp (-V.κ))^n := by
    rw [←Real.exp_nat_mul]; congr 1; ring
  rw [summand,abs_div,abs_of_pos hnr,abs_mul,abs_of_pos (Real.exp_pos _),hpow,div_le_iff₀ hnr]
  calc _ ≤ (bound V*n)*(Real.exp (-V.κ))^n :=
         mul_le_mul_of_nonneg_right (coeff_bound V 0 n) (pow_nonneg (Real.exp_pos _).le n)
       _ = _ := by ring

theorem value_eq : V.canonical 1 = ((∑' n, summand V n : ℝ):ℂ) := by
  have h := moment_eq V 0
  have he : ∀ n, BSDLogMomentEnclosure.term 0 (coeff V 0) V.κ n =
      (1/V.κ)*summand V n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · have hz : coeff V 0 0=0 := abs_nonpos_iff.mp (by simpa using coeff_bound V 0 0)
      simp [BSDLogMomentEnclosure.term,summand,hz]
    · have hI := OMACM8.cm8HE_integral_exp V.κ_pos hn
      have hker : BSDLogMomentEnclosure.kernel 0 (V.κ*n) = Real.exp (-V.κ*n)/(V.κ*n) := by
        simpa [BSDLogMomentEnclosure.kernel,neg_mul] using hI
      rw [BSDLogMomentEnclosure.term,hker,summand]
      ring
  rw [tsum_congr he,tsum_mul_left] at h
  have hm := V.derivative 0
  simp only [iteratedDeriv_zero] at hm
  change V.pair.Λ 1 * V.unitFactor 1 = _
  rw [hm,h]
  simp only [Model.unitFactor,Complex.cpow_one,Complex.Gamma_one,inv_one,mul_one,Complex.ofReal_mul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr V.κ_pos.ne']

theorem enclosure (H : ℕ) : ‖V.canonical 1 - (valueSum V H:ℂ)‖ ≤ valueError V H := by
  rw [value_eq,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact BSDGeometricEnclosure.enclosure (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr V.κ_pos)) (term_bound V) H

theorem nonzero_iff : V.canonical 1 ≠ 0 ↔ ∃ H : ℕ, valueError V H < |valueSum V H| := by
  rw [value_eq,ne_eq,Complex.ofReal_eq_zero]
  exact BSDGeometricEnclosure.nonzero_iff (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr V.κ_pos)) (term_bound V)

theorem weakBSD_rank_zero (hr : Module.finrank ℤ E.Point=0) :
    NumberField.WeakBSD E ↔ ∃ H : ℕ, valueError V H < |valueSum V H| := by
  rw [←nonzero_iff V]
  have h := (V.entire.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff
  constructor
  · rintro ⟨L,hL,ho⟩
    apply h.mp
    rw [meromorphicOrderAt_congr (V.continuation.unique hL 1),ho,hr]
    rfl
  · intro hn
    exact ⟨V.canonical,V.continuation,by rw [h.mpr hn,hr]; rfl⟩

end
end BSDEisensteinValueCertificate

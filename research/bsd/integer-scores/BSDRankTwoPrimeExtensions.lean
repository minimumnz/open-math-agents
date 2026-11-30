import BSDRankTwoCriterion
import BSDPrimeRankTwoWitnesses
import BSDRankTwoTailCertificates
import BSDSteppedMellin

/-! The positive-rank weak Birch and Swinnerton-Dyer equality for C₁₃₇ and C₂₅₇. -/
namespace BSDRankTwoPrimeExtensions
noncomputable section
open BSDRankSampling BSDRankTwoTailCertificates BSDCentralCertificate BSDSecondCertificate
open BSDPrimeAbel BSDSecondMellin BSDSteppedMellin OMABL

private theorem positive_of_bound {p M : ℕ} (hp : p.Prime) (ho : Odd p) (hM : 0<M)
    (hl : 0≤lowerWeight p) (h : majorant (twistCoeff p) (upperWeight p) M < stepBound p) :
    0 < moment p := by
  apply BSDSteppedMellin.moment_positive hp.pos
  have he (m : ℕ) : (twistCoeff p m:ℝ)=leadB_tw p m := by
    unfold leadB_tw; exact_mod_cast twistCoeff_eq hp ho m
  have hb : ∀ m : ℕ, |(twistCoeff p m:ℝ)|≤3*m := by simpa only [he] using leadB_tw_bound p
  obtain ⟨hlo,hhi,hu⟩ := bounds_weight hp.pos
  have hk : (11/10:ℝ)/p ≤ scale p := scale_lower hp.pos
  have H := sum_loss_le (twistCoeff p) hb (upperWeight p) (by unfold upperWeight; positivity)
    (by exact_mod_cast hu) (Real.exp_pos _).le hhi M hM
  simp only [he] at H
  apply lt_of_le_of_lt H
  apply lt_of_lt_of_le (by exact_mod_cast h : (majorant (twistCoeff p) (upperWeight p) M:ℝ)<(stepBound p:ℝ))
  have hweight : 0≤(lowerWeight p:ℝ) := by exact_mod_cast hl
  unfold stepBound weight
  push_cast
  have hscale : (11:ℝ)/(10*p) ≤ scale p := by simpa [div_div,mul_comm] using hk
  have hq : (lowerWeight p:ℝ) ≤ Real.exp (-scale p) := hlo
  apply mul_le_mul hscale _ (by positivity) (by unfold scale; positivity)
  gcongr

set_option maxRecDepth 10000 in
theorem moment_pos {p : ℕ} (hp : p=137 ∨ p=257) : 0 < moment p := by
  rcases hp with rfl|rfl
  · exact positive_of_bound (by decide) (by decide) (by decide) (by decide +kernel) bound137
  · exact positive_of_bound (by decide) (by decide) (by decide) (by decide +kernel) bound257

theorem weakBSD {p : ℕ} (hp : p=137 ∨ p=257) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (congruentCurve p) := by
  apply (BSDRankTwoCriterion.weakBSD_iff_of_rank_two _ _ _).mpr (moment_pos hp).ne'
  · rcases hp with rfl|rfl <;> decide +kernel
  · rcases hp with rfl|rfl <;> decide
  · rcases hp with rfl|rfl
    · exact BSDPrimeRankTwoWitnesses.rank_137
    · exact BSDPrimeRankTwoWitnesses.rank_257

theorem rank_and_order {p : ℕ} (hp : p=137 ∨ p=257) :
    Module.finrank ℤ (congruentCurve p).Point=2 ∧
    ∀ L, HasseWeil.HasMeromorphicContinuation (congruentCurve p) L → meromorphicOrderAt L 1=2 := by
  have hr : Module.finrank ℤ (congruentCurve p).Point=2 := by
    rcases hp with rfl|rfl
    · exact BSDPrimeRankTwoWitnesses.rank_137
    · exact BSDPrimeRankTwoWitnesses.rank_257
  obtain ⟨M,hM,hm⟩ := weakBSD hp
  refine ⟨hr,fun L hL ↦ ?_⟩
  rw [meromorphicOrderAt_congr (hL.unique hM 1),hm,hr]
  rfl

theorem partners {p : ℕ} (hp : p=137 ∨ p=257) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDTwoIsogenyMap.M 0 (4*(p:ℚ)^2)) ∧
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDTwoIsogenyMap.M (-6*(p:ℚ)) ((p:ℚ)^2)) ∧
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDTwoIsogenyMap.M (6*(p:ℚ)) ((p:ℚ)^2)) := by
  have : NeZero p := ⟨by rcases hp with rfl|rfl <;> decide⟩
  exact (BSDMarkedPartners.congruent_partners p).mp (weakBSD hp)

end
end BSDRankTwoPrimeExtensions

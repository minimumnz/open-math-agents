import BSDQuarticRebates
import BSDQuarticTailCertificate
import BSDHigherRankCertificates

/-! Central orders for the curve with rational rank four. -/
namespace BSDRankFourMellin
open MeasureTheory Set BSDRankSampling BSDSignedMellinModel BSDFirstMellinMoment
open BSDHigherRankMoments BSDWeightedMellinBounds BSDQuarticMellinKernel BSDQuarticCoefficients
open WeierstrassCurve.Affine
noncomputable section
local notation "E" => congruentCurve 29274

theorem quartic_positive : 0 < BSDHigherRankMoments.integral 29274 4 := by
  let k := OMARN.leadN_kappa 29274
  have hlo : (1/18640:ℝ)≤k := scale_bounds.1
  have hup : k≤1/18630 := scale_bounds.2
  have hb (m : ℕ) : |(coeff m:ℝ)|≤3*m := by
    obtain ⟨M,_⟩ := congruent_model (by decide +kernel : Squarefree 29274)
    simpa only [actual] using M.bound m
  have hq : Real.exp (-k)≤(BSDQuarticTailBounds.q:ℝ) := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num [BSDQuarticTailBounds.q])]
    norm_num [BSDQuarticTailBounds.q]
    linarith [Real.add_one_le_exp k]
  have hneg := BSDSecondCertificate.sum_loss_le coeff hb BSDQuarticTailBounds.q
    (by norm_num [BSDQuarticTailBounds.q]) (by norm_num [BSDQuarticTailBounds.q]) (Real.exp_pos (-k)).le hq 196608 (by decide)
  have ht := (Rat.cast_lt (K:=ℝ)).mpr BSDQuarticTailCertificate.upper
  push_cast at ht
  have hpos := BSDQuarticRebates.positive hlo hup hb (hneg.trans_lt ht)
  have he : (∫ t in Ioi (1:ℝ), (∑' m : ℕ, (coeff m:ℝ)*Real.exp (-k*m*t))*quartic.val t)=
      (1/5:ℝ)*BSDHigherRankMoments.integral 29274 4 := by
    unfold BSDHigherRankMoments.integral
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [BSDSignedMellinModel.series,actual,quartic]
    dsimp only [k]
    ring
  rw [he] at hpos
  linarith

theorem order_two_or_four (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) :
    meromorphicOrderAt L 1=2 ∨ meromorphicOrderAt L 1=4 := by
  have hs : Squarefree 29274 := by decide +kernel
  obtain ⟨i,hi⟩ := order_index hs L hL
  obtain ⟨M,hm⟩ := congruent_model hs
  have hlt : i≤2 := by
    by_contra! h
    have hz := (first_nonzero M L hL hi).1 2 h
    rw [moment_eq M hm] at hz
    exact quartic_positive.ne' hz
  obtain ⟨r,hr,_,hrlo,_⟩ := order_29274 L hL
  have he : r=parity 29274+2*i := by exact_mod_cast hr.symm.trans hi
  rw [show parity 29274=0 by decide,zero_add] at he
  rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
  · exact Or.inl hi
  · exact Or.inr hi

theorem weakBSD_iff : NumberField.WeakBSD E ↔ BSDHigherRankMoments.integral 29274 2=0 := by
  rw [at29274,and_iff_left quartic_positive.ne']

/-- The independent-character branch R3.H4.R1.H1 holds at every actual central order. -/
theorem characters (L : ℂ → ℂ) (r : ℕ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hr : meromorphicOrderAt L 1=r) : BSDHigherRankCertificates.Characters E r := by
  apply (BSDHigherRankCertificates.at29274 r).1.mpr
  rcases order_two_or_four L hL with h|h
  · have : r=2 := by exact_mod_cast hr.symm.trans h
    omega
  · have : r=4 := by exact_mod_cast hr.symm.trans h
    omega

end
end BSDRankFourMellin

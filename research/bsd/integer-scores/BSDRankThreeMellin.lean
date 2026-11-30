import BSDCubicMellinKernel
import BSDCubicTailCertificate
import BSDHigherRankMoments

/-! The cubic moment of the rank-three twist is strictly positive. This puts
its entire higher-analytic-rank case of weak BSD within the verified range. -/
namespace BSDRankThreeMellin
open MeasureTheory Set BSDRankSampling BSDSignedMellinModel BSDFirstMellinMoment
open BSDHigherRankMoments BSDWeightedMellinBounds BSDCubicMellinKernel
open WeierstrassCurve.Affine
noncomputable section

local notation "E" => congruentCurve 1254

theorem cubic_positive : 0 < BSDHigherRankMoments.integral 1254 3 := by
  let k := OMARN.leadN_kappa 1254
  let a := BSDEvenGaussianCoefficients.coeff
  have hlo : (1/800:ℝ)≤k := scale_bounds.1
  have hup : k≤1/798 := scale_bounds.2
  have hk : 0<k := by linarith
  have hb (m : ℕ) : |(a m:ℝ)|≤3*m := by
    obtain ⟨M,_⟩ := congruent_model (by decide +kernel : Squarefree 1254)
    simpa only [BSDEvenGaussianCoefficients.actual] using M.bound m
  have ha1 : (a 1:ℝ)=1 := by exact_mod_cast (show a 1=1 by decide +kernel)
  have hq := (exponential_bounds hlo hup).2
  have hneg := BSDSecondCertificate.sum_loss_le a hb (800/801) (by norm_num) (by norm_num)
    (Real.exp_pos (-k)).le (by push_cast; exact hq) 4000 (by decide)
  have htail : (BSDSecondCertificate.majorant a (800/801) 4000:ℝ)<4/25 := by
    have h := (Rat.cast_lt (K:=ℝ)).mpr BSDCubicTailCertificate.upper
    push_cast at h
    exact h
  have hpos := positive cubic hk (fun m ↦ (a m:ℝ)) hb ha1 (head_le hk)
    (hneg.trans_lt (htail.trans (first_term hlo hup)))
  have he : (∫ t in Ioi (1:ℝ), (∑' m : ℕ, (a m:ℝ)*Real.exp (-k*m*t))*cubic.val t)=
      (2/3:ℝ)*BSDHigherRankMoments.integral 1254 3 := by
    unfold BSDHigherRankMoments.integral
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [BSDSignedMellinModel.series,BSDEvenGaussianCoefficients.actual,cubic,abs_of_nonneg (Real.log_nonneg ht.le)]
    dsimp only [a,k]
    ring
  rw [he] at hpos
  linarith

theorem order_one_or_three (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) :
    meromorphicOrderAt L 1=1 ∨ meromorphicOrderAt L 1=3 := by
  have hs : Squarefree 1254 := by decide +kernel
  obtain ⟨i,hi⟩ := order_index hs L hL
  obtain ⟨M,hm⟩ := congruent_model hs
  have hlt : i≤1 := by
    by_contra! h
    have hz := (first_nonzero M L hL hi).1 1 h
    rw [moment_eq M hm] at hz
    exact cubic_positive.ne' hz
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact Or.inl hi
  · exact Or.inr hi

/-- R3.H4 for this curve, with the same continuation and order quantifiers
as the shared reduction. -/
theorem higher_rank_branch (L : ℂ → ℂ) (r : ℕ) (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hr : 2≤r) (ho : meromorphicOrderAt L 1=r) : Module.finrank ℤ (congruentCurve 1254).Point=r := by
  rcases order_one_or_three L hL with h|h
  · have : r=1 := by exact_mod_cast ho.symm.trans h
    omega
  · have : r=3 := by exact_mod_cast ho.symm.trans h
    rw [this,BSDHigherRankDescent.rank_1254]

theorem weakBSD_iff : NumberField.WeakBSD E ↔ BSDHigherRankMoments.integral 1254 1=0 := by
  rw [at1254,and_iff_left cubic_positive.ne']

/-- The remaining input is exactly the rank-one implication restricted to
this curve. The analytic rank-zero and higher-rank branches are settled. -/
theorem weakBSD_of_rank_one_implication
    (h : ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      meromorphicOrderAt L 1=1 → Module.finrank ℤ (congruentCurve 1254).Point=1) : NumberField.WeakBSD E := by
  obtain ⟨M,_⟩ := congruent_model (by decide +kernel : Squarefree 1254)
  refine ⟨M.canonical,M.continuation,?_⟩
  rcases order_one_or_three M.canonical M.continuation with ho|ho
  · have hh := h _ M.continuation ho
    rw [BSDHigherRankDescent.rank_1254] at hh; contradiction
  · rw [BSDHigherRankDescent.rank_1254]; exact ho

end
end BSDRankThreeMellin

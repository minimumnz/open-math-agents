import BSDFermatTwistParity
import BSDWeightedMellinBounds

/-! A sharper negative-term bound for the second logarithmic moment. -/
namespace BSDFermatSecondMomentBound
open BSDFermatTwistTheta BSDFermatTwistParity BSDSecondCertificate
open MeasureTheory Set
noncomputable section

theorem log_bound {t : ℝ} (ht : 1≤t) : (3/2:ℝ)*(Real.log t)^2≤t-1 := by
  let x := Real.log t
  have hx : 0≤x := Real.log_nonneg ht
  have h := Real.sum_le_exp_of_nonneg hx 6
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at h
  norm_num at h
  rw [show Real.exp x=t from Real.exp_log (by linarith)] at h
  have a : 0≤(x-3/2)^2*(x+3) := mul_nonneg (sq_nonneg _) (by linarith)
  have b : 0≤(x-3/2)^2*(x^2+3*x+27/4) := mul_nonneg (sq_nonneg _) (by positivity)
  have poly : 0≤1-x+x^2/6+x^3/24+x^4/120 := by
    nlinarith [sq_nonneg (x-291/160)]
  change 3/2*x^2≤t-1
  nlinarith [mul_nonneg hx poly]

private def W : BSDWeightedMellinBounds.Weight := {
  val := fun t ↦ (3/2:ℝ)*(Real.log t)^2
  measurable := by fun_prop
  nonneg := fun _ ↦ by positivity
  bound := fun _ ht ↦ log_bound ht }

/-- A rational inequality sufficient for a positive second moment of any sequence with the
coefficient bound and leading coefficient of a normalized elliptic-curve L-series. -/
theorem positive_of_majorant (a : ℕ → ℤ) (hb : ∀ n : ℕ, |(a n:ℝ)|≤3*n) (ha1 : a 1=1)
    (k : ℝ) (M : ℕ) (hM : 0<M) (l u : ℚ) (hl : 0<l)
    (hlk : (l:ℝ) ≤ k) (hku : k≤(u:ℝ)) (hu : u≤1)
    (hcert : majorant a (1/(1+l)) M <
      l*(3/2)*(9*(1-u)^21+7*(1-u)^55+9*(1-u)^149)) :
    0 < ∫ t in Ioi (1:ℝ), (∑' n : ℕ, (a n:ℝ)*Real.exp (-k*n*t))*(Real.log t)^2 := by
  let q := Real.exp (-k)
  have hlr : (0:ℝ)<l := by exact_mod_cast hl
  have hk : 0<k := hlr.trans_le hlk
  have hq : 0≤q := (Real.exp_pos _).le
  have hub : q≤((1/(1+l):ℚ):ℝ) := by
    push_cast; dsimp [q]; rw [Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by positivity); linarith [Real.add_one_le_exp k]
  have hlb : (1:ℝ)-u≤q := by dsimp [q]; linarith [Real.add_one_le_exp (-k)]
  have hq0 : (0:ℚ)≤1/(1+l) := by positivity
  have hq1 : (1:ℚ)/(1+l)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hn : (0:ℝ)≤1-u := by exact_mod_cast sub_nonneg.mpr hu
  have j : BSDWeightedMellinBounds.J W k=(3/2:ℝ)*BSDSecondIntegral.J k := by
    unfold BSDWeightedMellinBounds.J BSDSecondIntegral.J W
    simp_rw [show ∀ t : ℝ, Real.exp (-k*t)*(3/2*(Real.log t)^2)=3/2*(Real.exp (-k*t)*(Real.log t)^2) by intro t; ring]
    rw [integral_const_mul]
  have low : (3/2*BSDSteppedMellin.weight q)/k≤BSDWeightedMellinBounds.J W k := by
    rw [j,mul_div_assoc]; gcongr; exact BSDSteppedMellin.kernel_lower hk
  have loss := sum_loss_le a hb _ hq0 hq1 hq hub M hM
  have hc := (Rat.cast_lt (K:=ℝ)).mpr hcert
  push_cast at hc
  have negb : (∑' n, BSDSecondCertificate.loss (fun m ↦ (a m:ℝ)) q n)<k*(3/2*BSDSteppedMellin.weight q) := by
    apply lt_of_le_of_lt loss
    apply lt_of_lt_of_le hc
    unfold BSDSteppedMellin.weight
    rw [mul_assoc]
    gcongr
  have h := BSDWeightedMellinBounds.positive W hk _ hb (by simp [ha1]) low negb
  change 0<∫ t in Ioi (1:ℝ), _*(3/2*(Real.log t)^2) at h
  simp_rw [show ∀ a t : ℝ, a*(3/2*(Real.log t)^2)=3/2*(a*(Real.log t)^2) by intro a t; ring] at h
  rw [integral_const_mul] at h
  linarith


theorem positive_of_check (d M : ℕ) (hM : 0<M) (l u : ℚ) (hl : 0<l)
    (hlk : (l:ℝ) ≤ scale d) (hku : scale d≤(u:ℝ)) (hu : u≤1)
    (hcert : majorant (c d) (1/(1+l)) M <
      l*(3/2)*(9*(1-u)^21+7*(1-u)^55+9*(1-u)^149)) :
    0 < ∫ t in Ioi (1:ℝ), (∑' n : ℕ, (c d n:ℝ)*Real.exp (-scale d*n*t))*(Real.log t)^2 :=
  positive_of_majorant (c d) (fun n ↦ by exact_mod_cast bound d n) (first d) (scale d) M hM l u hl hlk hku hu hcert

end
end BSDFermatSecondMomentBound

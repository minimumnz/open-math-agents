import Conditional

namespace FriendlyGaussian
open Real Set

/-- The square-root parametrization removes the singularity of the overlap
derivative at perfect correlation. -/
theorem root_loss_derivative {u : ℝ} (hu : 0<u) (hu1 : u^2<1) (z : ℝ) :
    HasDerivAt (fun t => Q z - overlap (1-t^2) z)
      (exp (-(z^2)/(1-u^2))/(π*√(1-u^2))) u := by
  have h := ((overlap_derivative (sub_pos.mpr hu1) (by nlinarith [sq_pos_of_pos hu]) z).comp u
    (((hasDerivAt_id u).pow 2).const_sub 1)).const_sub (Q z)
  apply h.congr_deriv
  rw [show 1-(1-u^2)=u^2 by ring,sqrt_mul (sub_nonneg.mpr hu1.le),sqrt_sq hu.le]
  field_simp [hu.ne',pi_pos.ne',(sqrt_pos.mpr (sub_pos.mpr hu1)).ne']
  simp [mul_comm]

/-- Uniform lower bound on the loss of joint probability near perfect overlap. -/
theorem overlap_endpoint_loss {b δ R z : ℝ} (hb : 0<b) (hδ : b≤δ) (h1 : δ<1)
    (hz : |z|≤R) :
    exp (-(R^2)/(1-δ))/π * √b ≤ Q z - overlap (1-b) z := by
  let f (t : ℝ) := Q z - overlap (1-t^2) z
  let d (t : ℝ) := exp (-(z^2)/(1-t^2))/(π*√(1-t^2))
  have sb := sqrt_pos.mpr hb
  have bs := sq_sqrt hb.le
  have small (t : ℝ) (ht : t ∈ Icc 0 (√b)) : t^2≤b := by
    calc t^2 ≤ (√b)^2 := pow_le_pow_left₀ ht.1 ht.2 2
         _ = b := bs
  have cont : ContinuousOn f (Icc 0 (√b)) := by
    intro t ht
    have pos : 0<1-t^2 := by linarith [small t ht]
    have ac : ContinuousAt (fun v : ℝ => aspect (1-v^2)) t := by
      unfold aspect
      exact ((show ContinuousAt (fun v : ℝ => 1-(1-v^2)) t by fun_prop).div
        (by fun_prop) pos.ne').sqrt
    exact (continuousAt_const.sub ((angular_derivative _ z).continuousAt.comp ac)).continuousWithinAt
  obtain ⟨t,ht,mean⟩ := exists_hasDerivAt_eq_slope f d sb cont (fun t ht =>
    root_loss_derivative ht.1 (by linarith [small t ⟨ht.1.le,ht.2.le⟩]) z)
  have ht2 := small t ⟨ht.1.le,ht.2.le⟩
  have den : 0<1-t^2 := by linarith
  have sq : z^2≤R^2 := by simpa using pow_le_pow_left₀ (abs_nonneg z) hz 2
  have ee : exp (-(R^2)/(1-δ)) ≤ exp (-(z^2)/(1-t^2)) := by
    apply exp_le_exp.mpr
    simp only [neg_div, neg_le_neg_iff]
    exact div_le_div₀ (sq_nonneg _) sq (sub_pos.mpr h1) (by linarith)
  have sd : √(1-t^2)≤1 := (sqrt_le_one).mpr (by nlinarith [sq_nonneg t])
  have lower : exp (-(R^2)/(1-δ))/π ≤ d t := by
    unfold d
    exact div_le_div₀ (exp_pos _).le ee (mul_pos pi_pos (sqrt_pos.mpr den))
      (by nlinarith [mul_le_mul_of_nonneg_left sd pi_pos.le])
  have f0 : f 0 = 0 := by simp [f,overlap,aspect,F]
  rw [f0,sub_zero,sub_zero,eq_div_iff sb.ne'] at mean
  calc _ ≤ d t * √b := mul_le_mul_of_nonneg_right lower sb.le
       _ = _ := by simpa [f,bs] using mean

private theorem probability_log_loss {p q v : ℝ} (hp : 0<p) (hq : 0<q) (hq1 : q≤1)
    (hv : 0≤v) (hl : v≤q-p) : log p ≤ log q - v := by
  have logratio := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hp.ne' hq.ne'] at logratio
  have ratio : p/q ≤ 1-v := (div_le_iff₀ hq).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hq1 hv])
  linarith

private theorem entropy_upper {b : ℝ} (h1 : b<1) :
    -b*log b-(1-b)*log (1-b) ≤ b*(1-log b) := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr h1))
  rw [log_inv] at h
  have hm := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1.le)
  rw [mul_sub, mul_inv_cancel₀ (sub_pos.mpr h1).ne',mul_one] at hm
  linarith

private theorem penalty_mono {b δ q : ℝ} (hb : 0<b) (hδ : b≤δ)
    (hlog : log δ+log q≤ -1) :
    √b*(1-log b-log q) ≤ √δ*(1-log δ-log q) := by
  let f (u : ℝ) := √u*(1-log u-log q)
  have diff (u : ℝ) (hu : 0<u) : HasDerivAt f ((-1-log u-log q)/(2*√u)) u := by
    have h := ((hasDerivAt_id u).sqrt hu.ne').mul (((hasDerivAt_log hu.ne').const_sub 1).sub_const (log q))
    apply h.congr_deriv
    change 1/(2*√u)*(1-log u-log q) + √u*(-u⁻¹) = _
    field_simp [hu.ne',(sqrt_pos.mpr hu).ne']
    nlinarith [sq_sqrt hu.le]
  have mono : MonotoneOn f (Icc b δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun u hu => (diff u (hb.trans_le hu.1)).continuousAt.continuousWithinAt
    · exact fun u hu => (diff u (hb.trans_le (interior_subset hu).1)).differentiableAt.differentiableWithinAt
    · intro u hu
      have mem := interior_subset hu
      have pos := hb.trans_le mem.1
      rw [(diff u pos).deriv]
      apply div_nonneg _ (by positivity)
      linarith [log_le_log pos mem.2]
  exact mono ⟨le_rfl,hδ⟩ ⟨hδ,le_rfl⟩ hδ

open MeasureTheory

theorem overlap_strictMonoOn (z : ℝ) : StrictMonoOn (fun t => overlap t z) (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun t ht => (overlap_derivative ht.1 ht.2 z).continuousAt.continuousWithinAt
  · intro t ht
    have mt := interior_subset ht
    rw [(overlap_derivative mt.1 mt.2 z).deriv]
    exact div_pos (exp_pos _) (mul_pos (by positivity) (sqrt_pos.mpr (mul_pos mt.1 (sub_pos.mpr mt.2))))

theorem overlap_pos {s : ℝ} (hs : 0<s) (h1 : s<1) (z : ℝ) : 0<overlap s z := by
  have lo : 0<s/2 := by linarith
  have hi : s/2<1 := by linarith
  have nonneg : 0≤overlap (s/2) z := by
    rw [← joint_eq_overlap lo hi.le]; exact ENNReal.toReal_nonneg
  exact nonneg.trans_lt (overlap_strictMonoOn z ⟨lo,hi⟩ ⟨hs,h1⟩ (by linarith))

/-- The verifier's scalar test at δ implies the strict endpoint comparison
throughout the entire punctured interval, uniformly in the first threshold. -/
theorem boundary_score_lt_of_lower {b δ R z q : ℝ} (hb : 0<b) (hδ : b≤δ) (h1 : δ<1)
    (hz : |z|≤R) (hq : 0<q) (qr : q≤Q z) (hlog : log δ+log q≤ -1)
    (htest : √δ*(1-log δ-log q) < (1-δ)*(exp (-(R^2)/(1-δ))/π))
    (x y w : ℝ) :
    2*log 2 + 2*(-b*log b-(1-b)*log (1-b)) - 2*x^2 + 2*b*log (overlap b w)
        - 2*y^2 + 2*(1-b)*log (overlap (1-b) z)
      < 2*(-y^2+log 2+log (Q z)) := by
  let c := exp (-(R^2)/(1-δ))/π
  have hc : 0<c := div_pos (exp_pos _) pi_pos
  have b1 := hδ.trans_lt h1
  have q1 : Q z ≤ 1 := by rw [← Q_probability]; exact measureReal_le_one
  have logloss := probability_log_loss (overlap_pos (sub_pos.mpr b1) (by linarith) z)
    (hq.trans_le qr) q1 (mul_nonneg hc.le (sqrt_nonneg b)) (overlap_endpoint_loss hb hδ h1 hz)
  have lq := log_le_log hq qr
  have first : log (overlap b w) ≤ 0 := by
    apply log_nonpos (overlap_pos hb b1 w).le
    rw [← joint_eq_overlap hb b1.le]; exact measureReal_le_one
  have strict : √b*(1-log b-log q) < (1-b)*c := by
    calc _ ≤ _ := penalty_mono hb hδ hlog
         _ < (1-δ)*c := htest
         _ ≤ _ := by gcongr
  have pen := mul_lt_mul_of_pos_right strict (sqrt_pos.mpr hb)
  have fac : √b*(1-log b-log q)*√b = b*(1-log b-log q) := by
    rw [mul_right_comm, mul_self_sqrt hb.le]
  rw [fac] at pen
  have loss := mul_le_mul_of_nonneg_left logloss (sub_nonneg.mpr b1.le)
  nlinarith [entropy_upper b1, mul_nonpos_of_nonneg_of_nonpos hb.le first,
    mul_le_mul_of_nonneg_left lq hb.le, sq_nonneg x]

theorem boundary_score_lt {b δ R z : ℝ} (hb : 0<b) (hδ : b≤δ) (h1 : δ<1)
    (hz : |z|≤R) (hq : 0<Q R) (hlog : log δ+log (Q R)≤ -1)
    (htest : √δ*(1-log δ-log (Q R)) < (1-δ)*(exp (-(R^2)/(1-δ))/π))
    (x y w : ℝ) :
    2*log 2 + 2*(-b*log b-(1-b)*log (1-b)) - 2*x^2 + 2*b*log (overlap b w)
        - 2*y^2 + 2*(1-b)*log (overlap (1-b) z)
      < 2*(-y^2+log 2+log (Q z)) := by
  have qr : Q R ≤ Q z := by
    rw [← Q_probability,← Q_probability]
    exact measureReal_mono (Ioi_subset_Ioi (le_trans (le_abs_self _) hz))
  exact boundary_score_lt_of_lower hb hδ h1 hz hq qr hlog htest x y w

#print axioms overlap_endpoint_loss
#print axioms boundary_score_lt
end FriendlyGaussian

import Central
import MidpointBounds
import ScalarApprox

namespace FriendlyGaussian
open Real Set MeasureTheory
open scoped Interval

private theorem angular_sandwich {b : ℝ} (ha : 0≤aspect b) (z : ℝ) :
    Q z-aspect b/π ≤ overlap b z ∧ overlap b z ≤ Q z := by
  let a := aspect b
  let k (t : ℝ) := exp (-(z^2)*(1+t^2))/(1+t^2)
  have cont : Continuous k := by
    unfold k; exact Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)
  have low : 0 ≤ ∫ t in (0:ℝ)..a, k t :=
    intervalIntegral.integral_nonneg ha (fun t _ => by dsimp [k]; positivity)
  have up := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := a) ha
    (cont.intervalIntegrable _ _) (intervalIntegrable_const (c := (1:ℝ))) (fun t _ => by
      unfold k
      rw [div_le_one (by positivity)]
      exact (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))).trans
        (by nlinarith [sq_nonneg t]))
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at up
  change Q z-a/π ≤ Q z-(∫ t in (0:ℝ)..a, k t)/π ∧ Q z-(∫ t in (0:ℝ)..a, k t)/π ≤ Q z
  exact ⟨sub_le_sub_left (div_le_div_of_nonneg_right up pi_pos.le) _,sub_le_self _ (div_nonneg low pi_pos.le)⟩

private theorem tail_half {u : ℝ} (hu : 0≤u) : 1/2≤Q (-u) := by
  rw [← show Q 0=1/2 by simp [Q],← Q_probability,← Q_probability]
  exact measureReal_mono (Ioi_subset_Ioi (by linarith))

private theorem almost_full_faces {γ s : ℝ} (hg : γ∈Icc 0.24841950 0.24841960)
    (hs : s∈Ico 0.999 1) :
    0≤thresholdSlope γ s (-0.57) ∧ thresholdSlope γ s (-0.3)≤0 := by
  have s0 : 0<s := by linarith [hs.1]
  have a0 : 0≤aspect s := sqrt_nonneg _
  have a1 : aspect s ≤ 0.032 := by
    apply sqrt_le_iff.mpr
    exact ⟨by norm_num,(div_le_iff₀ s0).mpr (by linarith [hs.1])⟩
  have density (t : ℝ) (ht : t∈Icc 0 (1/3)) : 0.44 ≤ -fz s (-t) ∧ -fz s (-t) ≤ 0.6 := by
    have at0 := mul_nonneg a0 ht.1
    have at1 := mul_le_mul a1 ht.2 ht.1 (by norm_num)
    have q := q_negative_bounds at0
    have qu : Q (-(aspect s*t)) ≤ 0.51 := by
      have div : (aspect s*t)/√π ≤ 0.01 := (div_le_iff₀ (sqrt_pos.mpr pi_pos)).mpr
        (by linarith [rootpi_enclosure.1])
      linarith [q.2]
    have el : 0.88 ≤ exp (-t^2) := by
      have h := pow_le_pow_left₀ ht.1 ht.2 2
      linarith [(exp_neg_bounds (sq_nonneg t)).1]
    have eu := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t))
    unfold fz; rw [neg_sq,mul_neg]
    simp only [neg_mul,neg_div,neg_neg]
    constructor
    · apply (le_div_iff₀ (sqrt_pos.mpr pi_pos)).mpr
      nlinarith [mul_le_mul el (tail_half at0) (by norm_num : 0≤(1/2:ℝ)) (exp_pos _).le,rootpi_enclosure.2]
    · apply (div_le_iff₀ (sqrt_pos.mpr pi_pos)).mpr
      nlinarith [mul_le_mul eu qu (Q_pos _).le (by norm_num : (0:ℝ)≤1),rootpi_enclosure.1]
  let tl := -(γ+(-0.57))
  let tr := -(γ+(-0.3))
  have lm : tl∈Icc 0 (1/3) := ⟨by dsimp [tl]; linarith [hg.2],by dsimp [tl]; linarith [hg.1]⟩
  have rm : tr∈Icc 0 (1/3) := ⟨by dsimp [tr]; linarith [hg.2],by dsimp [tr]; linarith [hg.1]⟩
  have lp : 0.6 ≤ overlap s (-tl) := by
    have q := (q_negative_bounds lm.1).1
    have cube := pow_le_pow_left₀ lm.1 lm.2 3
    have grow : 0.15 ≤ (tl-tl^3/3)/√π := (le_div_iff₀ (sqrt_pos.mpr pi_pos)).mpr (by
      have tmin : 0.32≤tl := by dsimp [tl]; linarith [hg.2]
      linarith [rootpi_enclosure.2])
    have loss : aspect s/π ≤ 0.05 := (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_d2])
    linarith [(angular_sandwich a0 (-tl)).1]
  have rp : overlap s (-tr) ≤ 0.55 := by
    have q := (q_negative_bounds rm.1).2
    have tmax : tr≤0.06 := by dsimp [tr]; linarith [hg.1]
    have div : tr/√π ≤0.05 := (div_le_iff₀ (sqrt_pos.mpr pi_pos)).mpr (by linarith [rootpi_enclosure.1])
    linarith [(angular_sandwich a0 (-tr)).2]
  have dL := (density tl lm).2
  have dR := (density tr rm).1
  have left : -1 ≤ fz s (-tl)/overlap s (-tl) := (le_div_iff₀ (overlap_pos s0 hs.2 _)).mpr (by linarith)
  have right : fz s (-tr)/overlap s (-tr) ≤ -0.8 := (div_le_iff₀ (overlap_pos s0 hs.2 _)).mpr (by linarith)
  simp only [tl,tr,neg_neg] at left right
  unfold thresholdSlope
  constructor
  · linarith [mul_le_mul_of_nonneg_left left (show 0≤2*s by linarith),hs.2]
  · linarith [mul_le_mul_of_nonneg_left right (show 0≤2*s by linarith),hs.1]

/-- Strict endpoint comparison up to the full cutoff .001, uniformly over the
critical window and both unbounded threshold coordinates. -/
theorem full_endpoint_strict {γ b : ℝ} (hg : γ∈Icc 0.24841950 0.24841960)
    (hb : 0<b) (hu : b≤0.001) (x y : ℝ) : score γ b x y < 2*firstPeak γ := by
  have s : 1-b∈Ico 0.999 1 := ⟨by linarith,by linarith⟩
  have f := almost_full_faces hg s
  obtain ⟨v,hv,up⟩ := threshold_restrict (show 0<1-b by linarith) s.2
    (by norm_num) f.1 f.2 y
  have zrange : |γ+v|≤1/3 := abs_le.mpr ⟨by linarith [hg.1,hv.1],by linarith [hg.2,hv.2]⟩
  have half : 1/2≤Q (γ+v) := by
    simpa only [neg_neg] using tail_half (show 0≤ -(γ+v) by linarith [hg.2,hv.2])
  have ld : -7≤log (0.001:ℝ) := by
    apply (le_log_iff_exp_le (by norm_num)).mpr
    rw [exp_neg,show (7:ℝ)=(7:ℕ)*1 by norm_num,exp_nat_mul,← one_div]
    apply (div_le_iff₀ (pow_pos (exp_pos _) _)).mpr
    have e := pow_le_pow_left₀ (by norm_num : 0≤(2.7:ℝ)) (by linarith [exp_one_gt_d9] : (2.7:ℝ)≤exp 1) 7
    linarith
  have lhalf : -0.7≤log (1/2:ℝ) := by rw [one_div,log_inv]; linarith [log_two_lt_d9]
  have sum : log (0.001:ℝ)+log (1/2:ℝ)≤ -1 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<0.001), log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)]
  have p : (0.28:ℝ)≤exp (-((1/3:ℝ)^2)/(1-0.001))/π := by
    apply (le_div_iff₀ pi_pos).mpr
    linarith [add_one_le_exp (-((1/3:ℝ)^2)/(1-0.001)),pi_lt_d4]
  have test : √(0.001:ℝ)*(1-log 0.001-log (1/2)) < (1-0.001)*(exp (-((1/3:ℝ)^2)/(1-0.001))/π) := by
    have rt : √(0.001:ℝ) ≤ 0.032 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have bound := mul_le_mul_of_nonneg_left (show 1-log (0.001:ℝ)-log (1/2)≤8.7 by linarith) (sqrt_nonneg (0.001:ℝ))
    linarith
  have cmp := boundary_score_lt_of_lower hb hu (by norm_num) zrange (by norm_num) half sum test x v (γ+x)
  have ent : binEntropy b = -b*log b-(1-b)*log (1-b) := by simp [binEntropy]; ring
  have orig : score γ b x y ≤ score γ b x v := by unfold score; linarith
  apply orig.trans_lt
  unfold score scoreTerm; rw [ent]
  have peak := firstScore_le_peak γ v
  unfold firstScore at peak
  linarith

#print axioms full_endpoint_strict
end FriendlyGaussian

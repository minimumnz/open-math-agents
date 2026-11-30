import Critical
namespace FriendlyGaussian
open Real Set MeasureTheory
open scoped Interval

private theorem gaussian_lower : (1:ℝ)/256 ≤ Q 1.25 := by
  have hi : Integrable (fun x : ℝ => exp (-x^2)) := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
  have split := intervalIntegral.integral_interval_add_Ioi (a := (1.25:ℝ)) (b := 2)
    hi.integrableOn hi.integrableOn
  have e4 : exp (-4) ≥ 1/81 := by
    rw [exp_neg, show (4:ℝ) = (4:ℕ)*1 by norm_num, exp_nat_mul]
    simpa [show (3:ℝ)^4=81 by norm_num] using (one_div_le_one_div_of_le (pow_pos (exp_pos 1) 4)
      (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 4))
  have int := intervalIntegral.integral_mono_on (a := (1.25:ℝ)) (b := 2)
    (μ := volume) (f := fun _ => (1:ℝ)/81) (g := fun x => exp (-x^2))
    (by norm_num) intervalIntegrable_const hi.intervalIntegrable
    (fun x hx => by
      apply e4.trans (exp_le_exp.mpr _)
      have h := pow_le_pow_left₀ (show 0≤x by linarith [hx.1]) hx.2 2
      linarith)
  rw [intervalIntegral.integral_const] at int
  have tail : 0 ≤ ∫ x in Ioi (2:ℝ), exp (-x^2) := integral_nonneg (fun x => (exp_pos _).le)
  have root : √π ≤ 2 := (sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_four]⟩)
  rw [Q_tail,le_div_iff₀ (sqrt_pos.mpr pi_pos)]
  simp only [smul_eq_mul] at int
  linarith

private theorem exp_neg_nat_le (n : Nat) :
    exp (-(n:ℝ)) ≤ 1/(2.5:ℝ)^n := by
  rw [exp_neg,show (n:ℝ) = (n:ℝ)*1 by ring,exp_nat_mul]
  simpa using (one_div_le_one_div_of_le (by positivity : 0<(2.5:ℝ)^n)
    (pow_le_pow_left₀ (by norm_num : 0≤(2.5:ℝ)) (by linarith [exp_one_gt_d9] : 2.5≤exp 1) n))

private theorem delta_log_lower : -16 ≤ log (0.000001:ℝ) := by
  apply (le_log_iff_exp_le (by norm_num)).mpr
  exact (exp_neg_nat_le 16).trans (by norm_num)

private theorem q_log_lower : -7 ≤ log (Q 1.25) := by
  apply (le_log_iff_exp_le (Q_pos _)).mpr
  exact ((exp_neg_nat_le 7).trans (by norm_num : 1/(2.5:ℝ)^7 ≤1/256)).trans gaussian_lower

theorem endpoint_log_numeric : log (0.000001:ℝ)+log (Q 1.25)≤ -1 := by
  have hq : log (Q 1.25) ≤ 0 := by
    apply log_nonpos (Q_pos _).le
    rw [← Q_probability]; exact measureReal_le_one
  have hd : log (0.000001:ℝ)≤ -1 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    rw [exp_neg]
    simpa [one_div] using (show (0.000001:ℝ) ≤ 1/exp 1 from (le_div_iff₀ (exp_pos _)).mpr
      (by linarith [exp_one_lt_three]))
  linarith

theorem endpoint_loss_numeric :
    √(0.000001:ℝ)*(1-log (0.000001:ℝ)-log (Q 1.25)) <
      (1-0.000001)*(exp (-(1.25^2)/(1-0.000001))/π) := by
  have e2 : (1:ℝ)/9 ≤ exp (-2) := by
    rw [exp_neg, show (2:ℝ)=(2:ℕ)*1 by norm_num,exp_nat_mul]
    simpa [show (3:ℝ)^2=9 by norm_num] using (one_div_le_one_div_of_le (pow_pos (exp_pos 1) 2)
      (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 2))
  have ec := e2.trans (exp_le_exp.mpr (by norm_num : (-2:ℝ) ≤ -(1.25^2)/(1-0.000001)))
  have ed : (1:ℝ)/36 ≤ exp (-(1.25^2)/(1-0.000001))/π := (le_div_iff₀ pi_pos).mpr
    (by linarith [pi_lt_four])
  rw [show √(0.000001:ℝ)=0.001 from (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  linarith [delta_log_lower,q_log_lower]

theorem endpoint_far_numeric : 2*log 2+2*binEntropy 0.000001-2 < -0.1 := by
  let d : ℝ := 0.000001
  have pos : 0<1-d := by norm_num [d]
  have h := log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [log_inv] at h
  have hm := mul_le_mul_of_nonneg_left h pos.le
  rw [mul_sub,mul_inv_cancel₀ pos.ne',mul_one] at hm
  change 2*log 2+2*binEntropy d-2 < _
  simp only [binEntropy,log_inv]
  dsimp [d] at *
  linarith [delta_log_lower,log_two_lt_d9]

#print axioms endpoint_far_numeric
#print axioms endpoint_loss_numeric
#print axioms endpoint_log_numeric
end FriendlyGaussian

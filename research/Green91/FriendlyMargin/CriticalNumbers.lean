import ScalarApprox
namespace FriendlyGaussian
open Real

private theorem score_lt_iff (γ x v : ℝ) :
    firstScore γ x < v ↔ 2*Q (γ+x)<exp (v+x^2) := by
  rw [← log_lt_iff_lt_exp (mul_pos (by norm_num) (Q_pos _)), log_mul (by norm_num) (Q_pos _).ne']
  unfold firstScore; constructor <;> intro h <;> linarith

private theorem lt_score_iff (γ x v : ℝ) :
    v < firstScore γ x ↔ exp (v+x^2)<2*Q (γ+x) := by
  rw [← lt_log_iff_exp_lt (mul_pos (by norm_num) (Q_pos _)), log_mul (by norm_num) (Q_pos _).ne']
  unfold firstScore; constructor <;> intro h <;> linarith

private theorem exp_bounds {x l r : ℝ} (hx : |x|≤1)
    (a : l≤e8 x-|x|^8*9/322560) (b : e8 x+|x|^8*9/322560≤r) :
    l≤exp x ∧ exp x≤r := by
  obtain ⟨p,q⟩ := abs_le.mp (e8_bound hx)
  constructor <;> linarith

theorem critical_low_numeric : 0<firstScore 0.24841951 (-0.445183267) := by
  have q := q_bounds_of_poly (t := 0.196763757) (l := 0.609595902) (r := 0.609595904)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [gp]) (by norm_num [gp])
  have e := exp_bounds (x := (0:ℝ)+(-0.445183267)^2) (l := 1.219191751) (r := 1.219191754)
    (by norm_num) (by norm_num [e8,ep]) (by norm_num [e8,ep])
  apply (lt_score_iff _ _ _).mpr
  rw [show (0.24841951:ℝ)+(-0.445183267)= -0.196763757 by norm_num]
  linarith [q.1,e.2]

theorem critical_high_numeric : firstScore 0.24841959 (-0.44518333) +
    (firstSlope 0.24841959 (-0.44518333))^2/4 < 0 := by
  have q := q_bounds_of_poly (t := 0.19676374) (l := 0.609595893) (r := 0.609595895)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [gp]) (by norm_num [gp])
  have e := exp_bounds (x := (-0.00000001:ℝ)+(-0.44518333)^2) (l := 1.219191807) (r := 1.219191810)
    (by norm_num) (by norm_num [e8,ep]) (by norm_num [e8,ep])
  have z : (0.24841959:ℝ)+(-0.44518333) = -0.19676374 := by norm_num
  have upper : firstScore 0.24841959 (-0.44518333) < -0.00000001 := by
    apply (score_lt_iff _ _ _).mpr
    rw [z]; linarith [q.2,e.1]
  have f := exp_bounds (x := -(-0.19676374:ℝ)^2) (l := 0.962023913) (r := 0.962023916)
    (by norm_num) (by norm_num [e8,ep]) (by norm_num [e8,ep])
  have prod := mul_le_mul q.1 rootpi_enclosure.1 (by norm_num) (Q_pos _).le
  have prod' := mul_le_mul q.2 rootpi_enclosure.2 (sqrt_nonneg _) (by norm_num)
  let ratio := exp (-(-0.19676374:ℝ)^2)/(Q (-0.19676374)*√π)
  have pos := mul_pos (Q_pos (-0.19676374)) (sqrt_pos.mpr pi_pos)
  have lb : 0.8903≤ratio := (le_div_iff₀ pos).mpr (by linarith [f.1])
  have ub : ratio≤0.8904 := (div_le_iff₀ pos).mpr (by linarith [f.2])
  have de : firstSlope 0.24841959 (-0.44518333) = -2*(-0.44518333)-ratio := by
    unfold firstSlope ratio; rw [z]; ring
  rw [de]
  nlinarith [mul_nonneg (sub_nonneg.mpr lb) (sub_nonneg.mpr ub)]

theorem peak_lower_numeric : -0.0000003 < 4*firstScore 0.24841960 (-0.4451833) := by
  have q := q_bounds_of_poly (t := 0.1967637) (l := 0.609595871) (r := 0.609595874)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [gp]) (by norm_num [gp])
  have e := exp_bounds (x := (-0.000000075:ℝ)+(-0.4451833)^2) (l := 1.219191695) (r := 1.219191699)
    (by norm_num) (by norm_num [e8,ep]) (by norm_num [e8,ep])
  have lower : -0.000000075 < firstScore 0.24841960 (-0.4451833) := by
    apply (lt_score_iff _ _ _).mpr
    rw [show (0.24841960:ℝ)+(-0.4451833) = -0.1967637 by norm_num]
    linarith [q.1,e.2]
  linarith

#print axioms critical_low_numeric
#print axioms critical_high_numeric
#print axioms peak_lower_numeric
end FriendlyGaussian

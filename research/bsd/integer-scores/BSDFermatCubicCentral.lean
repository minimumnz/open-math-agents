import BSDFermatCubicDual
import BSDCentralCertificate

/-! A lower bound for the central sum from the first three coefficients. -/
namespace BSDFermatCubicCentral
open BSDMordellScaling BSDFermatCubicCoefficients

/-- If the coefficients at 1, 2 and 3 are 1, 0 and 0, the damped central sum
is at least one quarter of its leading term whenever exp(−κ) ≤ 1/2. -/
theorem leading_bound {c : ℕ → ℤ} (hc : ∀ n : ℕ, |c n| ≤ 3*(n:ℤ))
    (h1 : c 1 = 1) (h2 : c 2 = 0) (h3 : c 3 = 0) {κ : ℝ}
    (hx : Real.exp (-κ) ≤ 1/2) : Real.exp (-κ)/4 ≤
    ∑' m : ℕ, (c m : ℝ)*Real.exp (-κ*m)/m := by
  let x := Real.exp (-κ)
  have hp : 0 < x := Real.exp_pos _
  have hu : x ≤ ((1/2:ℚ):ℝ) := by norm_num [x]; exact hx
  have h := BSDCentralCertificate.lowerHorner_sound hc 4 0 (1/2) hp.le
    (by simpa using hp.le) hu (by norm_num) 1 3
  have hr : BSDCentralCertificate.lowerHorner c 4 0 (1/2) 1 3 = 1 := by
    norm_num [BSDCentralCertificate.lowerHorner,h1,h2,h3]
  rw [hr] at h
  norm_num only [Int.cast_one, Nat.cast_ofNat] at h
  let term (m : ℕ) : ℝ := (c m : ℝ)*Real.exp (-κ*m)/m
  have hpow (m : ℕ) : Real.exp (-κ*m) = x^m := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hq : x < 1 := by dsimp [x]; linarith
  have hs : Summable term := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hp.le hq).mul_left 3)
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [term]
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    dsimp [term]
    rw [abs_div, abs_mul, hpow, abs_of_nonneg (pow_nonneg hp.le _),
      abs_of_pos hm', div_le_iff₀ hm']
    have hb : |(c m : ℝ)| ≤ 3*(m:ℝ) := by exact_mod_cast hc m
    nlinarith [mul_le_mul_of_nonneg_right hb (pow_nonneg hp.le m)]
  have he : (∑' j : ℕ, term (j+1)) = x*∑' j : ℕ, ((c (1+j):ℝ)/(1+j:ℕ))*x^j := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    dsimp [term]
    rw [hpow, pow_succ, Nat.add_comm j 1]
    ring
  change x/4 ≤ ∑' m, term m
  rw [hs.tsum_eq_zero_add, he, show term 0 = 0 by simp [term], zero_add]
  change 1 ≤ 4 * ∑' j : ℕ, ((c (1+j):ℝ)/(1+j:ℕ))*x^j at h
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

noncomputable def scale : ℝ := 2*Real.pi/Real.sqrt 27

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem positive : 0 < ∑' m : ℕ, ((curve (16 : ℚ)).LFunction m : ℝ) *
    Real.exp (-scale*m) / m := by
  have hp : 0 < Real.sqrt 27 := by positivity
  have hk : 1 ≤ scale := by
    apply (le_div_iff₀ hp).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 27), Real.pi_gt_three]
  have hx : Real.exp (-scale) ≤ 1/2 := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr hk]
  refine (div_pos (Real.exp_pos _) (by norm_num : (0:ℝ)<4)).trans_le
    (leading_bound BSDFermatCubicDual.bound ?_ (coeff_zero (by decide)) (coeff_zero (by decide)) hx)
  rw [coeff]; decide +kernel

end BSDFermatCubicCentral

import Mathlib

/-! Rational enclosures of the half-Mellin scale and its exponential. -/
namespace BSDHalfMomentFrequency

noncomputable def frequency (N : ℕ) := 2*Real.pi/Real.sqrt N

theorem frequency_bounds (N : ℕ) (lo hi : ℚ) (hN : 0<N) (hl : 0<lo) (hh : 0<hi)
    (a : lo^2*N ≤ (2*(314159/100000:ℚ))^2)
    (b : (2*(314160/100000:ℚ))^2 ≤ hi^2*N) :
    (lo:ℝ) ≤ frequency N ∧ frequency N ≤ (hi:ℝ) := by
  have hl' : 0<(lo:ℝ) := by exact_mod_cast hl
  have hh' : 0<(hi:ℝ) := by exact_mod_cast hh
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have s := Real.sqrt_pos.mpr hn
  have aa : (lo:ℝ)^2*N ≤ (2*(314159/100000:ℝ))^2 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr a
    push_cast at h; exact h
  have bb : (2*(314160/100000:ℝ))^2 ≤ (hi:ℝ)^2*N := by
    have h := (Rat.cast_le (K:=ℝ)).mpr b
    push_cast at h; exact h
  rw [←Real.sq_sqrt hn.le,←mul_pow] at aa bb
  have l := le_of_sq_le_sq aa (by norm_num : (0:ℝ)≤2*(314159/100000))
  have u := le_of_sq_le_sq bb (mul_nonneg hh'.le s.le)
  unfold frequency
  exact ⟨(le_div_iff₀ s).mpr (by linarith [Real.pi_gt_d6]),
    (div_le_iff₀ s).mpr (by linarith [Real.pi_lt_d6])⟩

theorem q_bounds (lo hi ql qu : ℚ) {c : ℝ} (hl : 0<lo) (hh : hi≤1)
    (lc : (lo:ℝ)≤c) (ch : c≤(hi:ℝ))
    (a : ql ≤ (1-hi/64)^64) (b : 1 ≤ qu*(1+lo/64)^64) :
    (ql:ℝ) ≤ Real.exp (-c) ∧ Real.exp (-c) ≤ (qu:ℝ) := by
  have lc' : 0<(lo:ℝ) := by exact_mod_cast hl
  have hh' : (hi:ℝ)≤1 := by exact_mod_cast hh
  have abslo : (0:ℝ)≤1-hi/64 := by linarith
  have e : Real.exp (-c)=Real.exp (-c/64)^64 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  have ep : Real.exp c=Real.exp (c/64)^64 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  have aa : (ql:ℝ) ≤ (1-(hi:ℝ)/64)^64 := by exact_mod_cast a
  have bb : (1:ℝ) ≤ (qu:ℝ)*(1+(lo:ℝ)/64)^64 := by exact_mod_cast b
  constructor
  · rw [e]; apply aa.trans; apply pow_le_pow_left₀ abslo
    linarith [Real.add_one_le_exp (-c/64)]
  · rw [Real.exp_neg,←one_div,div_le_iff₀ (Real.exp_pos _),ep]
    have pos : (0:ℝ)<(1+(lo:ℝ)/64)^64 := by positivity
    have qu0 : 0≤(qu:ℝ) := nonneg_of_mul_nonneg_left (by linarith : (0:ℝ)≤qu*(1+(lo:ℝ)/64)^64) pos
    apply bb.trans; apply mul_le_mul_of_nonneg_left _ qu0
    apply pow_le_pow_left₀ (by positivity)
    linarith [Real.add_one_le_exp (c/64)]

end BSDHalfMomentFrequency

import BSDSignedMellinModel
import Mathlib.NumberTheory.ZetaValues

/-! Uniform bounds from an elementary majorant for the Hasse–Weil coefficients. -/
namespace BSDFourierEnvelope
open BSDSignedMellinModel MeasureTheory Filter Set Complex
open scoped Topology
noncomputable section

private theorem zeta_lt_two : Real.pi^2/6<2 := by
  nlinarith [Real.pi_lt_d4,Real.pi_pos,sq_nonneg (Real.pi-3.1416),
    mul_pos (by linarith [Real.pi_lt_d4] : 0<3.2-Real.pi) (by linarith [Real.pi_pos] : 0<3.2+Real.pi)]

theorem series_bound {c : ℕ → ℝ} (hb : ∀ n : ℕ, |c n|≤3*n) {κ t : ℝ} (hk : 0<κ) (ht : 0<t) :
    |series c κ t| ≤ (6*(10:ℕ).factorial:ℝ)/(κ*t)^10 := by
  let A : ℝ := 3*(10:ℕ).factorial/(κ*t)^10
  have hA : 0≤A := by dsimp [A]; positivity
  have hterm (n : ℕ) : ‖c n*Real.exp (-κ*n*t)‖ ≤ A*(1/(n:ℝ)^2) := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [OMACM8.cm8HE_c_zero hb]
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
    let x := κ*(n:ℝ)*t
    have hx : 0<x := by dsimp [x]; positivity
    have he : Real.exp (-x) ≤ (10:ℕ).factorial/x^10 := by
      rw [Real.exp_neg,le_div_iff₀ (show 0<x^10 by positivity),inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
      have h := (div_le_iff₀ (by positivity : 0<((10:ℕ).factorial:ℝ))).mp
        (Real.pow_div_factorial_le_exp x hx.le 10)
      linarith
    have heq : -κ*(n:ℝ)*t= -x := by dsimp [x]; ring
    rw [heq,Real.norm_eq_abs,abs_mul,Real.abs_exp]
    calc
      _ ≤ (3*n)*((10:ℕ).factorial/x^10) := mul_le_mul (hb n) he (Real.exp_pos _).le (by positivity)
      _ = A*(1/(n:ℝ)^9) := by dsimp [A,x]; field_simp
      _ ≤ _ := by gcongr <;> norm_num
  have H := tsum_of_norm_bounded (hasSum_zeta_two.mul_left A) hterm
  change ‖∑' n, c n*Real.exp (-κ*n*t)‖ ≤ _ 
  apply H.trans
  calc A*(Real.pi^2/6) ≤ A*2 := by gcongr; exact zeta_lt_two.le
       _ = _ := by dsimp [A]; ring

/-- The first Dirichlet coefficient dominates the remaining terms at s = 5. -/
theorem dirichlet_lower {c : ℕ → ℝ} (hb : ∀ n : ℕ, |c n|≤3*n) (hc : c 1=1)
    (hs : LSeriesSummable (fun n ↦ (c n:ℂ)) 5) :
    (1:ℝ)/4 ≤ ‖LSeries (fun n ↦ (c n:ℂ)) 5‖ := by
  let f := LSeries.term (fun n ↦ (c n:ℂ)) 5
  have hterm (j : ℕ) : ‖f (j+2)‖ ≤ (3/4:ℝ)*(1/((j+2:ℕ):ℝ)^2) := by
    let n := j+2
    have hn : 0<n := by dsimp [n]; omega
    have hn2 : (2:ℝ)≤n := by exact_mod_cast (by dsimp [n]; omega : 2≤n)
    change ‖LSeries.term _ _ n‖ ≤ 3/4*(1/(n:ℝ)^2)
    rw [LSeries.term_of_ne_zero (by omega : n≠0)]
    simp only [Complex.cpow_ofNat,norm_div,Complex.norm_real,Real.norm_eq_abs,norm_pow,
      Complex.norm_natCast]
    calc
      _ ≤ 3*(n:ℝ)/(n:ℝ)^5 := by gcongr; apply hb
      _ ≤ _ := by
        have hsq : (4:ℝ)≤(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-2)]
        field_simp
        nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (by positivity : 0≤(n:ℝ)^2)]
  have hh := hasSum_zeta_two.summable
  have rest := hh.sum_add_tsum_nat_add 2
  rw [hasSum_zeta_two.tsum_eq] at rest
  norm_num [Finset.sum_range_succ] at rest
  have major := ((summable_nat_add_iff 2).mpr hh).hasSum.mul_left (3/4:ℝ)
  have H := tsum_of_norm_bounded major hterm
  have htail : ‖∑' j, f (j+2)‖ ≤ 3/4 := by
    apply H.trans
    norm_num only [Nat.cast_add,Nat.cast_ofNat,one_div]
    linarith [zeta_lt_two]
  have hs' : Summable f := hs
  have e := hs'.sum_add_tsum_nat_add 2
  have hf : ∑ i ∈ Finset.range 2, f i=1 := by simp [Finset.sum_range_succ,f,LSeries.term,hc]
  rw [hf] at e
  change 1/4 ≤ ‖∑' i, f i‖
  rw [←e]
  have h := norm_sub_le (1+∑' j, f (j+2)) (∑' j, f (j+2))
  rw [add_sub_cancel_right,norm_one] at h
  linarith

end
end BSDFourierEnvelope

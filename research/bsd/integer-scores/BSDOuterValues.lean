import BSDQuadraticInput
import BSDFourierEnvelope

/-! Bounds on a vertical line and at a fixed real point for every rational
Weierstrass L-series. The quadratic coefficient input comes from the team's
merged proof of R2.H2. -/
namespace BSDOuterValues
open Complex MeasureTheory Set
noncomputable section

private theorem coefficients (E : WeierstrassCurve ℚ) :
    E.LFunction 1=1 ∧ ∀ n : ℕ, |(E.LFunction n:ℝ)| ≤ (n:ℝ)^2 := by
  obtain ⟨hm,hp⟩ := BSDQuadraticInput.BSDCrude.LFunction_rat_props E
  exact ⟨hm.map_one,BSDQuadraticInput.coeff_le_sq_of_prime_pow _ hm (fun p k h ↦ hp p h k)⟩

private theorem zeta_two_lt : Real.pi^2/6<2 := by
  nlinarith [mul_pos (by linarith [Real.pi_lt_d4] : 0<3.2-Real.pi) (by linarith [Real.pi_pos] : 0<3.2+Real.pi)]

theorem ninth (E : WeierstrassCurve ℚ) {s : ℂ} (hs : s.re=9) : ‖E.LSeries s‖≤2 := by
  have H (n : ℕ) : ‖LSeries.term ((↑) ∘ E.LFunction) s n‖ ≤ 1/(n:ℝ)^2 := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
    rw [LSeries.norm_term_eq,if_neg hn.ne',hs]
    simp only [Function.comp_apply,Complex.norm_intCast,Real.rpow_ofNat]
    calc _ ≤ (n:ℝ)^2/(n:ℝ)^9 := by gcongr; exact (coefficients E).2 n
         _ = 1/(n:ℝ)^7 := by field_simp
         _ ≤ 1/(n:ℝ)^2 := by gcongr <;> norm_num
  exact (tsum_of_norm_bounded hasSum_zeta_two H).trans zeta_two_lt.le

theorem fifth (E : WeierstrassCurve ℚ) : (1:ℝ)/2 ≤ ‖E.LSeries 5‖ := by
  let f := LSeries.term ((↑) ∘ E.LFunction) 5
  have hterm (j : ℕ) : ‖f (j+2)‖ ≤ (1/2:ℝ)*(1/((j+2:ℕ):ℝ)^2) := by
    let n := j+2
    have h2 : (2:ℝ)≤n := by exact_mod_cast (by dsimp [n]; omega : 2≤n)
    change ‖LSeries.term _ _ n‖ ≤ 1/2*(1/(n:ℝ)^2)
    rw [LSeries.norm_term_eq,if_neg (by dsimp [n]; omega : n≠0)]
    norm_num only [show (5:ℂ).re=5 by norm_num,Real.rpow_ofNat,Function.comp_apply,Complex.norm_intCast]
    calc _ ≤ (n:ℝ)^2/(n:ℝ)^5 := by gcongr; exact (coefficients E).2 n
         _ = 1/(n:ℝ)^3 := by field_simp
         _ ≤ _ := by rw [pow_succ _ 2]; field_simp; nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg (n:ℝ))]
  have hh := hasSum_zeta_two.summable
  have rest := hh.sum_add_tsum_nat_add 2
  rw [hasSum_zeta_two.tsum_eq] at rest
  norm_num [Finset.sum_range_succ] at rest
  have major := ((summable_nat_add_iff 2).mpr hh).hasSum.mul_left (1/2:ℝ)
  have H := tsum_of_norm_bounded major hterm
  have htail : ‖∑' j, f (j+2)‖ ≤ 1/2 := by
    apply H.trans
    norm_num only [Nat.cast_add,Nat.cast_ofNat,one_div]; linarith [zeta_two_lt]
  have hs : Summable f := (summable_nat_add_iff 2).mp (Summable.of_norm_bounded major.summable hterm)
  have e := hs.sum_add_tsum_nat_add 2
  have hf : ∑ i ∈ Finset.range 2, f i=1 := by
    simp [Finset.sum_range_succ,f,LSeries.term,(coefficients E).1]
  rw [hf] at e
  change 1/2 ≤ ‖∑' i, f i‖
  rw [←e]
  have h := norm_sub_le (1+∑' j, f (j+2)) (∑' j, f (j+2))
  rw [add_sub_cancel_right,norm_one] at h; linarith

theorem gamma_line {s : ℂ} (hs : s.re=9) : ‖Complex.Gamma s‖≤40320 := by
  rw [Complex.Gamma_eq_integral (by rw [hs]; norm_num),Complex.GammaIntegral]
  have hI := Real.GammaIntegral_convergent (by norm_num : (0:ℝ)<9)
  have h := norm_integral_le_of_norm_le hI (f:=fun t : ℝ ↦ ((Real.exp (-t):ℝ):ℂ)*(t:ℂ)^(s-1)) (by
    rw [ae_restrict_iff' measurableSet_Ioi]
    apply ae_of_all
    intro t ht
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos (show 0<t from ht),Complex.sub_re,Complex.one_re,hs])
  apply h.trans
  rw [← Real.Gamma_eq_integral (by norm_num : 0<(9:ℝ))]
  norm_num [Real.Gamma_ofNat_eq_factorial]

end
end BSDOuterValues

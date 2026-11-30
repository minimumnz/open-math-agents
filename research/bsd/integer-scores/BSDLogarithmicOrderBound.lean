import BSDMellinDisk
import BSDFirstMellinMoment

/-! An explicit upper bound for the central analytic order, uniform in the
squarefree congruent-number parameter. -/
namespace BSDLogarithmicOrderBound
open BSDSignedMellinModel BSDFourierEnvelope BSDMellinDisk BSDFirstMellinMoment
open BSDRankSampling BSDMellinVariation WeierstrassCurve WeierstrassCurve.Affine Complex
noncomputable section

private theorem fifth {E : Affine ℚ} {p : ℕ} (M : Model E p) :
    6 ≤ M.scale^5*‖M.kernel.completed 5‖ := by
  have he : (fun n ↦ (coefficient E n:ℂ))=(↑) ∘ E.LFunction := by funext n; simp [coefficient]
  have hs : LSeriesSummable (fun n ↦ (coefficient E n:ℂ)) 5 := he ▸ M.summable 5 (by norm_num)
  have hl := dirichlet_lower M.bound M.first hs
  have H := OMACM8.cm8HE_mellin_theta_eq M.scale_pos (OMACM8.cm8HE_c_zero M.bound) M.bound
    (show (0:ℝ)<(5:ℂ).re by norm_num) hs
  change M.kernel.completed 5 = _ at H
  have hG : Complex.Gamma 5=24 := by norm_num [Complex.Gamma_ofNat_eq_factorial]
  rw [H,hG,Complex.cpow_neg,Complex.cpow_ofNat,norm_mul,norm_mul,norm_inv,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos M.scale_pos]
  have h24 : ‖(24:ℂ)‖=24 := by norm_num
  rw [h24]
  have heq (x : ℝ) : M.scale^5 * (24*(M.scale^5)⁻¹*x)=24*x := by field_simp [M.scale_pos.ne']
  rw [heq]; linarith

/-- Any weight-two Fourier model with normalized first coefficient and the
linear coefficient bound has an explicit central order estimate. -/
theorem model_bound {E : Affine ℚ} {p : ℕ} (M : Model E p) (L : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation E L) :
    ∃ k : ℕ, meromorphicOrderAt L 1=k ∧ (2:ℝ)^k*M.scale^5 ≤ 7257600 := by
  have h5 := fifth M
  have hn : M.kernel.completed 5≠0 := by intro hz; rw [hz,norm_zero,mul_zero] at h5; norm_num at h5
  have hfinite := OMATW.tw4ORD_analyticOrderAt_ne_top M.kernel.entire hn 1
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp hfinite
  refine ⟨k,?_,?_⟩
  · rw [M.order_eq L hL,(M.kernel.entire.analyticAt 1).meromorphicOrderAt_eq,hk.symm]
    simp
  · let B : ℝ := 6*(10:ℕ).factorial/M.scale^10
    have hK := M.scale_pos
    have hb (t : ℝ) (ht : 0<t) : |M.kernel.theta t| ≤ B/t^10 := by
      change |series _ _ t|≤_
      rw [show B/t^10=(6*(10:ℕ).factorial:ℝ)/(M.scale*t)^10 by dsimp [B]; rw [mul_pow,div_div]]
      exact series_bound M.bound hK ht
    have H := schwarz_order M.kernel.entire hk.symm (fun _ hz ↦ disk_bound M.kernel (B:=B) hb hz)
    have H' : (2:ℝ)^k * ‖M.kernel.completed 5‖ * M.scale^10 ≤ 2*(6*(10:ℕ).factorial:ℝ) := by
      apply (le_div_iff₀ (pow_pos hK 10)).mp
      simpa [B,mul_div_assoc] using H
    norm_num at H'
    have hstep := mul_le_mul_of_nonneg_left h5 (by positivity : 0≤(2:ℝ)^k*M.scale^5)
    nlinarith only [H',hstep]

private theorem scale_lower {N : ℕ} (hs : Squarefree N) : 1 ≤ OMARN.leadN_kappa N*N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
  unfold OMARN.leadN_kappa
  split_ifs
  · have hh : Real.sqrt 8≤Real.pi := by
      have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤8)
      nlinarith [Real.pi_gt_three,Real.sqrt_nonneg 8]
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hh)]
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hn.le (by linarith [Real.pi_gt_three] : 0≤Real.pi-2)]

theorem exponential_bound {N : ℕ} (hs : Squarefree N) (L : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation (congruentCurve N) L) :
    ∃ k : ℕ, meromorphicOrderAt L 1=k ∧ 2^k≤7257600*N^5 := by
  obtain ⟨M,hM⟩ := congruent_model hs
  obtain ⟨k,hk,hb⟩ := model_bound M L hL
  refine ⟨k,hk,?_⟩
  have hκ := scale_lower hs
  rw [←hM] at hκ
  have hpow := pow_le_pow_left₀ zero_le_one hκ 5
  rw [one_pow,mul_pow] at hpow
  have H : (2:ℝ)^k ≤ 7257600*(N:ℝ)^5 := calc
    _ ≤ (2:ℝ)^k*(M.scale^5*(N:ℝ)^5) := le_mul_of_one_le_right (by positivity) hpow
    _ = (2^k*M.scale^5)*(N:ℝ)^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)
  exact_mod_cast H

def cutoff (N : ℕ) := 22+5*Nat.clog 2 N

private theorem bound_cutoff {k N : ℕ} (h : 2^k≤7257600*N^5) : k≤cutoff N := by
  have hn := Nat.le_pow_clog (by decide : 1<2) N
  have H : 2^k < 2^(23+5*Nat.clog 2 N) := calc
    _ ≤ 7257600*(2^(Nat.clog 2 N))^5 := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 5))
    _ < 2^23*(2^(Nat.clog 2 N))^5 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = _ := by rw [←pow_mul,←pow_add,Nat.mul_comm (Nat.clog 2 N) 5]
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp H
  unfold cutoff; omega

theorem central_order_le {N : ℕ} (hs : Squarefree N) (L : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation (congruentCurve N) L) :
    ∃ k : ℕ, meromorphicOrderAt L 1=k ∧ k≤cutoff N := by
  obtain ⟨k,hk,hb⟩ := exponential_bound hs L hL
  exact ⟨k,hk,bound_cutoff hb⟩

theorem finite_moments {N : ℕ} (hs : Squarefree N) (M : Model (congruentCurve N) (parity N)) :
    NumberField.WeakBSD (congruentCurve N) ↔
      ∃ i : ℕ, parity N+2*i≤cutoff N ∧ Module.finrank ℤ (congruentCurve N).Point=parity N+2*i ∧
        (∀ j < i, moment M j=0) ∧ moment M i≠0 := by
  rw [BSDFirstMellinMoment.weakBSD_iff hs M]
  constructor
  · rintro ⟨i,hr,h⟩
    obtain ⟨k,hk,hb⟩ := central_order_le hs _ M.continuation
    have hi := (order_iff hs M _ M.continuation i).mpr h
    have he : k=parity N+2*i := by exact_mod_cast hk.symm.trans hi
    exact ⟨i,he ▸ hb,hr,h⟩
  · rintro ⟨i,_,h⟩; exact ⟨i,h⟩

end
end BSDLogarithmicOrderBound

import Critical
namespace FriendlyGaussian
open Real Set

/-- Degree-five exponential polynomial and the integrated Gaussian polynomial. -/
noncomputable def ep (x : ℝ) := 1+x+x^2/2+x^3/6+x^4/24+x^5/120
noncomputable def gp (x : ℝ) := x-x^3/3+x^5/10-x^7/42+x^9/216-x^11/1320

theorem ep_bound {x : ℝ} (hx : |x|≤1) :
    |exp x-ep x| ≤ |x|^6*7/4320 := by
  have h := Real.exp_bound hx (by norm_num : 0<(6:ℕ))
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  unfold ep
  convert h using 2; ring

private theorem gp_deriv (x : ℝ) : HasDerivAt gp (ep (-x^2)) x := by
  have d := hasDerivAt_id x
  apply (((((d.sub ((d.pow 3).div_const 3)).add ((d.pow 5).div_const 10)).sub
    ((d.pow 7).div_const 42)).add ((d.pow 9).div_const 216)).sub
    ((d.pow 11).div_const 1320)).congr_deriv
  unfold ep; simp only [id_eq]; norm_num; ring

theorem rootpi_enclosure : 1.77245385090 ≤ √π ∧ √π ≤ 1.77245385091 := by
  constructor
  · apply (le_sqrt (by norm_num) pi_pos.le).mpr
    linarith [pi_gt_d20]
  · apply sqrt_le_iff.mpr
    constructor <;> linarith [pi_lt_d20]

/-- An absolute enclosure, uniform on the interval used by the critical bracket. -/
theorem q_small {t : ℝ} (ht : 0≤t) (hu : t≤0.2) :
    |(Q (-t)-1/2)*√π - gp t| ≤ 0.000000000002 := by
  let H (u : ℝ) := (Q (-u)-1/2)*√π - gp u
  have d (u : ℝ) : HasDerivAt H (exp (-u^2)-ep (-u^2)) u := by
    have q := (Q_derivative (-u)).comp u (hasDerivAt_id u).neg
    apply (((q.sub_const (1/2)).mul_const (√π)).sub (gp_deriv u)).congr_deriv
    simp [div_mul_cancel₀ _ (sqrt_pos.mpr pi_pos).ne']
  have h0 : H 0=0 := by simp [H,Q,gp]
  rcases eq_or_lt_of_le ht with rfl|ht'
  · change |H 0|≤_; rw [h0]; norm_num
  obtain ⟨u,mem,h⟩ := exists_hasDerivAt_eq_slope H (fun u => exp (-u^2)-ep (-u^2)) ht'
    (fun u _ => (d u).continuousAt.continuousWithinAt) (fun u _ => d u)
  rw [h0,sub_zero,sub_zero,eq_div_iff ht'.ne'] at h
  change |H t|≤_
  rw [← h,abs_mul,abs_of_pos ht']
  have sq := pow_le_pow_left₀ mem.1.le (mem.2.le.trans hu) 2
  have absq : |-(u^2)| ≤ 0.04 := by rw [abs_neg,abs_of_nonneg (sq_nonneg _)]; linarith
  have err := ep_bound (absq.trans (by norm_num))
  have p6 := pow_le_pow_left₀ (abs_nonneg _) absq 6
  calc _ ≤ ((0.04:ℝ)^6*7/4320)*0.2 := by gcongr; linarith
       _ ≤ _ := by norm_num

theorem q_bounds_of_poly {t l r : ℝ} (ht : 0≤t) (hu : t≤0.2) (hl : 1/2≤l) (hr : 1/2≤r)
    (low : (l-1/2)*1.77245385091+0.000000000002 ≤ gp t)
    (high : gp t+0.000000000002 ≤ (r-1/2)*1.77245385090) :
    l ≤ Q (-t) ∧ Q (-t) ≤ r := by
  obtain ⟨a,b⟩ := abs_le.mp (q_small ht hu)
  obtain ⟨s₁,s₂⟩ := rootpi_enclosure
  constructor
  · have m := mul_le_mul_of_nonneg_left s₂ (sub_nonneg.mpr hl)
    have res : (l-1/2)*√π ≤ (Q (-t)-1/2)*√π := by linarith
    linarith [(le_of_mul_le_mul_right res (sqrt_pos.mpr pi_pos))]
  · have m := mul_le_mul_of_nonneg_left s₁ (sub_nonneg.mpr hr)
    have res : (Q (-t)-1/2)*√π ≤ (r-1/2)*√π := by linarith
    linarith [(le_of_mul_le_mul_right res (sqrt_pos.mpr pi_pos))]

/-- Eight Taylor terms suffice for the exponential tests in the critical bracket. -/
noncomputable def e8 (x : ℝ) :=
  ep x + x^6/720 + x^7/5040

theorem e8_bound {x : ℝ} (hx : |x|≤1) :
    |exp x-e8 x| ≤ |x|^8*9/322560 := by
  have h := Real.exp_bound hx (by norm_num : 0<(8:ℕ))
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  unfold e8 ep
  convert h using 2; ring

#print axioms q_bounds_of_poly
end FriendlyGaussian

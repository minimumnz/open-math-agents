import Curvature
import ScalarApprox
namespace FriendlyGaussian
open Real Set

/-- A mean-value representation anchored at independent Gaussian coordinates. -/
theorem overlap_secant {l r b : ℝ} (hl : 0<l) (hr : r<1) (hb : b∈Icc l r)
    (hh : (1/2:ℝ)∈Icc l r) (z : ℝ) :
    ∃ s∈Icc l r, overlap b z = (Q z)^2+(b-1/2)*fb s z := by
  have sec (a d : ℝ) (h : a<d) (ha : l≤a) (hd : d≤r) :
      ∃ s∈Icc l r, fb s z*(d-a)=overlap d z-overlap a z := by
    have diff (x : ℝ) (hx : x∈Icc a d) := overlap_derivative (hl.trans_le (ha.trans hx.1))
      ((hx.2.trans hd).trans_lt hr) z
    obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope (fun t => overlap t z) (fun t => fb t z) h
      (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => diff t ⟨ht.1.le,ht.2.le⟩)
    exact ⟨s,⟨ha.trans hs.1.le,hs.2.le.trans hd⟩,(eq_div_iff (sub_pos.mpr h).ne').mp eq⟩
  rcases lt_trichotomy b (1/2) with h|eq|h
  · obtain ⟨s,hs,e⟩ := sec _ _ h hb.1 hh.2
    rw [overlap_half] at e
    exact ⟨s,hs,by linarith⟩
  · subst b; exact ⟨_,hh,by rw [overlap_half,sub_self,zero_mul,add_zero]⟩
  · obtain ⟨s,hs,e⟩ := sec _ _ h hh.1 hb.2
    rw [overlap_half] at e
    exact ⟨s,hs,by linarith⟩

/-- Elementary bounds with rational operations for the small negative exponential. -/
theorem exp_neg_bounds {u : ℝ} (hu : 0≤u) :
    1-u ≤ exp (-u) ∧ exp (-u) ≤ 1/(1+u) := by
  constructor
  · linarith [add_one_le_exp (-u)]
  · rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp u])

/-- Bounds obtained by integrating 1-x² ≤ exp(-x²) ≤ 1. -/
theorem q_negative_bounds {t : ℝ} (ht : 0≤t) :
    1/2+(t-t^3/3)/√π ≤ Q (-t) ∧ Q (-t) ≤ 1/2+t/√π := by
  let A (x : ℝ) := (Q (-x)-1/2)*√π
  have d (x : ℝ) : HasDerivAt A (exp (-x^2)) x := by
    have q := (Q_derivative (-x)).comp x (hasDerivAt_id x).neg
    apply ((q.sub_const (1/2)).mul_const (√π)).congr_deriv
    simp [div_mul_cancel₀ _ (sqrt_pos.mpr pi_pos).ne']
  have init : A 0=0 := by simp [A,Q]
  have low (x : ℝ) := ((d x).sub (hasDerivAt_id x)).add (((hasDerivAt_id x).pow 3).div_const 3)
  have up (x : ℝ) := (hasDerivAt_id x).sub (d x)
  have l := monotone_of_deriv_nonneg (fun x => (low x).differentiableAt) (fun x => by
    rw [(low x).deriv]; simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one]
    linarith [(exp_neg_bounds (sq_nonneg x)).1])
  have u := monotone_of_deriv_nonneg (fun x => (up x).differentiableAt) (fun x => by
    rw [(up x).deriv]; linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))])
  have ll := l ht
  have uu := u ht
  simp [Pi.add_apply,Pi.sub_apply,init] at ll uu
  dsimp [A] at ll uu
  constructor
  · rw [← le_sub_iff_add_le',div_le_iff₀ (sqrt_pos.mpr pi_pos)]; linarith
  · rw [← sub_le_iff_le_add',le_div_iff₀ (sqrt_pos.mpr pi_pos)]; linarith

#print axioms overlap_secant
#print axioms q_negative_bounds
end FriendlyGaussian

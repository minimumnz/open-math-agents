import Boundary

namespace FriendlyGaussian
open Real Set Filter
open scoped Topology

/-- A positive differentiable density with concave logarithm has a log-concave
positive survival function. The boundary conditions specify the integration constant. -/
theorem log_concave_tail {p g : ℝ → ℝ} (hp : ∀ x, 0<p x) (hg : ∀ x, 0<g x)
    (dp : ∀ x, HasDerivAt p (-g x) x) (dg : Differentiable ℝ g)
    (lp : Tendsto p atTop (𝓝 0)) (lg : Tendsto g atTop (𝓝 0))
    (conc : ConcaveOn ℝ univ (fun x => log (g x))) :
    ConcaveOn ℝ univ (fun x => log (p x)) := by
  have ld (x : ℝ) := (dg x).hasDerivAt.log (hg x).ne'
  have anti := conc.antitoneOn_deriv (fun x _ => (ld x).differentiableAt)
  have bound (x : ℝ) : 0 ≤ deriv g x * p x + (g x)^2 := by
    let r := deriv g x / g x
    let h (t : ℝ) := r * p t + g t
    have dh (t : ℝ) : HasDerivAt h (r*(-g t)+deriv g t) t :=
      ((dp t).const_mul r).add (dg t).hasDerivAt
    have mono : AntitoneOn h (Ici x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici x)
      · exact fun t _ => (dh t).continuousAt.continuousWithinAt
      · exact fun t _ => (dh t).differentiableAt.differentiableWithinAt
      · intro t ht
        have hxt : x≤t := interior_subset ht
        have hratio := anti (mem_univ x) (mem_univ t) hxt
        rw [(ld t).deriv,(ld x).deriv] at hratio
        have := (div_le_iff₀ (hg t)).mp hratio
        rw [(dh t).deriv]
        dsimp [r]; linarith
    have lim : Tendsto h atTop (𝓝 0) := by simpa [h] using (lp.const_mul r).add lg
    have atx : 0≤h x := le_of_tendsto lim (eventually_atTop.mpr ⟨x,fun t ht =>
      mono (le_refl x) ht ht⟩)
    have prod := mul_nonneg atx (hg x).le
    dsimp [h,r] at prod
    field_simp [(hg x).ne'] at prod
    nlinarith
  have dlog (x : ℝ) := (dp x).log (hp x).ne'
  apply Antitone.concaveOn_univ_of_deriv (fun x => (dlog x).differentiableAt)
  have hd (x : ℝ) := ((dg x).hasDerivAt.neg.div (dp x) (hp x).ne')
  have rat : Antitone (fun x => -g x/p x) := by
    apply antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    simp only [Pi.neg_apply]
    nlinarith [bound x]
  intro x y hxy
  rw [(dlog x).deriv,(dlog y).deriv]
  exact rat hxy

private theorem exp_limit : Tendsto (fun x : ℝ => exp (-x^2)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (α := ℝ) (by norm_num : (2:ℕ)≠0)))

theorem Q_pos (x : ℝ) : 0<Q x := by
  have anti : StrictAnti Q := strictAnti_of_deriv_neg (fun x => by
    rw [(Q_derivative x).deriv]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (exp_pos _)) (sqrt_pos.mpr pi_pos))
  have h : 0≤Q (x+1) := by rw [← Q_probability]; exact ENNReal.toReal_nonneg
  exact h.trans_lt (anti (show x<x+1 by linarith))

private theorem negsq : ConcaveOn ℝ univ (fun x : ℝ => -x^2) :=
  (even_two.convexOn_pow (𝕜 := ℝ)).neg

theorem Q_log_concave : ConcaveOn ℝ univ (fun x => log (Q x)) := by
  let g (x : ℝ) := exp (-x^2)/√π
  apply log_concave_tail (g := g) Q_pos (fun x => div_pos (exp_pos _) (sqrt_pos.mpr pi_pos))
  · exact fun x => by simpa [g,neg_div] using Q_derivative x
  · dsimp [g]; fun_prop
  · exact qlimit
  · simpa [g] using exp_limit.div_const (√π)
  · simpa [g,log_div (exp_pos _).ne' (sqrt_pos.mpr pi_pos).ne',sub_eq_add_neg,Pi.add_def] using
      negsq.add_const (-log (√π))

theorem overlap_log_concave {s : ℝ} (hs : 0<s) (h1 : s<1) :
    ConcaveOn ℝ univ (fun x => log (overlap s x)) := by
  let a := aspect s
  let g (x : ℝ) := (2/√π)*exp (-x^2)*Q (a*x)
  have ha : 0<a := sqrt_pos.mpr (div_pos (sub_pos.mpr h1) hs)
  have hk : 0<(2:ℝ)/√π := by positivity
  have qd : Differentiable ℝ Q := fun x => (Q_derivative x).differentiableAt
  apply log_concave_tail (g := g) (overlap_pos hs h1)
    (fun x => mul_pos (mul_pos hk (exp_pos _)) (Q_pos _))
  · intro x
    apply (overlap_threshold s x).congr_deriv
    dsimp [g,a]; ring
  · dsimp [g]; fun_prop
  · exact angular_limit ha.le
  · have lim := ((exp_limit.const_mul (2/√π)).mul (qlimit.comp (tendsto_id.const_mul_atTop ha)))
    simpa [g] using lim
  · have qa : ConcaveOn ℝ univ (fun x => log (Q (a*x))) :=
      by simpa [Function.comp_def,smul_eq_mul] using Q_log_concave.comp_linearMap (a • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    have h := ((concaveOn_const (log (2/√π)) (convex_univ (𝕜 := ℝ) (E := ℝ))).add negsq).add qa
    simpa only [g,log_mul (mul_pos hk (exp_pos _)).ne' (Q_pos _).ne',
      log_mul hk.ne' (exp_pos _).ne',log_exp,Pi.add_def] using h

#print axioms Q_log_concave
#print axioms overlap_log_concave
end FriendlyGaussian

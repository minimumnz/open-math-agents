import Gaussian
namespace FriendlyGaussian
open Real Set
/-- Taylor polynomials for exp(-x), indexed by the number of terms. -/
noncomputable def expPoly : Nat → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => expPoly n x + (-x)^n / n.factorial

private theorem term_deriv (n : Nat) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (-t)^(n+1)/((n+1).factorial:ℝ)) (-((-x)^n / n.factorial)) x := by
  apply (((hasDerivAt_id x).neg.pow (n+1)).div_const _).congr_deriv
  simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,id_eq,Pi.neg_apply,Nat.factorial_succ,Nat.cast_mul]
  field_simp [show (n:ℝ)+1≠0 by positivity,show (n.factorial:ℝ)≠0 by positivity]

private theorem expPoly_deriv (n : Nat) (x : ℝ) :
    HasDerivAt (expPoly (n+1)) (-expPoly n x) x := by
  induction n with
  | zero => simpa [expPoly] using hasDerivAt_const x (1:ℝ)
  | succ n ih =>
    apply (ih.add (term_deriv n x)).congr_deriv
    change -expPoly n x + -((-x)^n/n.factorial) = -(expPoly n x+(-x)^n/n.factorial)
    ring

/-- If a residual starts at zero and the absolute value of its derivative is
bounded by g', its absolute value is bounded by the increment of g. -/
private theorem residual_bound {r g r' g' : ℝ → ℝ} (dr : ∀ x, HasDerivAt r (r' x) x)
    (dg : ∀ x, HasDerivAt g (g' x) x) (r0 : r 0=0) (g0 : g 0=0)
    (dom : ∀ x, 0≤x → |r' x|≤g' x) {x : ℝ} (hx : 0≤x) : |r x|≤g x := by
  have mono {f f' : ℝ → ℝ} (df : ∀ x, HasDerivAt f (f' x) x)
      (pos : ∀ x, 0≤x → 0≤f' x) : f 0≤f x := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
      (fun y _ => (df y).continuousAt.continuousWithinAt)
      (fun y _ => (df y).differentiableAt.differentiableWithinAt) _ (show (0:ℝ)∈Ici 0 by simp) (show x∈Ici 0 from hx) hx
    exact fun y hy => (df y).deriv ▸ pos y (interior_subset hy)
  have a := mono (fun u => (dg u).sub (dr u)) (fun u hu => by linarith [(abs_le.mp (dom u hu)).2])
  have b := mono (fun u => (dg u).add (dr u)) (fun u hu => by linarith [(abs_le.mp (dom u hu)).1])
  simp [Pi.sub_apply,Pi.add_apply,g0,r0] at a b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem expPoly_error (n : Nat) {x : ℝ} (hx : 0≤x) :
    |exp (-x)-expPoly n x| ≤ x^n/n.factorial := by
  induction n generalizing x with
  | zero => simpa [expPoly] using exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  | succ n ih =>
    have rem (u : ℝ) := (((hasDerivAt_id u).neg.exp).sub (expPoly_deriv n u))
    have maj (u : ℝ) : HasDerivAt (fun t : ℝ => t^(n+1)/((n+1).factorial:ℝ)) (u^n/n.factorial) u := by
      apply (((hasDerivAt_id u).pow (n+1)).div_const _).congr_deriv
      simp [Nat.factorial_succ]; field_simp
    have init (k : Nat) : expPoly (k+1) 0=1 := by
      induction k with
      | zero => norm_num [expPoly]
      | succ k h => change expPoly (k+1) 0 + (-0:ℝ)^(k+1)/_ = 1; simp [h]
    apply residual_bound rem maj _ _ _ hx
    · simp [init]
    · simp
    · intro u hu
      simpa [neg_sub,sub_eq_add_neg,add_comm] using (show |-(exp (-u)-expPoly n u)|≤_ by rw [abs_neg]; exact ih hu)

/-- Termwise primitive of the Taylor polynomial of exp(-t²), based at zero. -/
noncomputable def gaussianPoly : Nat → ℝ → ℝ
  | 0, _ => 0
  | n+1, t => gaussianPoly n t + (-1:ℝ)^n*t^(2*n+1)/((2*(n:ℝ)+1)*n.factorial)

private theorem monomial_primitive (n : Nat) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t^(2*n+1)/((2*(n:ℝ)+1)*n.factorial))
      (x^(2*n)/n.factorial) x := by
  apply (((hasDerivAt_id x).pow (2*n+1)).div_const _).congr_deriv
  simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,id_eq,mul_one]
  field_simp [show 2*(n:ℝ)+1≠0 by positivity,show (n.factorial:ℝ)≠0 by positivity]

private theorem gaussianPoly_deriv (n : Nat) (x : ℝ) :
    HasDerivAt (gaussianPoly n) (expPoly n (x^2)) x := by
  induction n with
  | zero => exact hasDerivAt_const x 0
  | succ n ih =>
    have h := ih.add ((monomial_primitive n x).const_mul ((-1:ℝ)^n))
    have e : (fun t => gaussianPoly n t+(-1:ℝ)^n*(t^(2*n+1)/((2*(n:ℝ)+1)*n.factorial))) =
        gaussianPoly (n+1) := by funext t; change _ = gaussianPoly n t+_; ring
    rw [← e]
    apply h.congr_deriv
    change _ = expPoly n (x^2)+(-(x^2))^n/n.factorial
    rw [show -(x^2)=(-1:ℝ)*x^2 by ring,mul_pow,← pow_mul]; ring

theorem gaussianPoly_error (n : Nat) {x : ℝ} (hx : 0≤x) :
    |(Q (-x)-1/2)*√π-gaussianPoly n x| ≤ x^(2*n+1)/((2*(n:ℝ)+1)*n.factorial) := by
  let r (u : ℝ) := (Q (-u)-1/2)*√π-gaussianPoly n u
  have dr (u : ℝ) : HasDerivAt r (exp (-u^2)-expPoly n (u^2)) u := by
    have q := (Q_derivative (-u)).comp u (hasDerivAt_id u).neg
    apply ((((q.sub_const (1/2)).mul_const (√π))).sub (gaussianPoly_deriv n u)).congr_deriv
    simp [div_mul_cancel₀ _ (sqrt_pos.mpr pi_pos).ne']
  have init (k : Nat) : gaussianPoly k 0=0 := by
    induction k with
    | zero => rfl
    | succ k ih => change gaussianPoly k 0+_ = 0; simp [ih]
  apply residual_bound dr (monomial_primitive n) _ _ _ hx
  · simp [r,Q,init]
  · simp
  · intro u _
    simpa only [← pow_mul] using expPoly_error n (sq_nonneg u)

private theorem Q_reflect (x : ℝ) : Q x + Q (-x) = 1 := by
  have d (t : ℝ) : HasDerivAt (fun u => Q u + Q (-u)) 0 t := by
    apply ((Q_derivative t).add ((Q_derivative (-t)).comp t (hasDerivAt_id t).neg)).congr_deriv
    simp
  have h := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) x 0
  norm_num [show Q 0=1/2 by simp [Q]] at h
  exact h

theorem gaussianPoly_uniform (x : ℝ) (hx : |x|≤3) :
    |(Q (-x)-1/2)*√π-gaussianPoly 60 x| ≤ 1/10^22 := by
  have pos {v : ℝ} (hv : 0≤v) (hu : v≤3) :
      |(Q (-v)-1/2)*√π-gaussianPoly 60 v| ≤ 1/10^22 := by
    apply (gaussianPoly_error 60 hv).trans
    apply (div_le_iff₀ (by positivity)).mpr
    apply (pow_le_pow_left₀ hv hu _).trans
    norm_num [Nat.factorial]
  rcases le_total 0 x with h|h
  · exact pos h ((le_abs_self _).trans hx)
  · have h' := pos (neg_nonneg.mpr h) ((neg_le_abs _).trans hx)
    have odd (n : Nat) : gaussianPoly n (-x)= -gaussianPoly n x := by
      induction n with
      | zero => simp [gaussianPoly]
      | succ n ih =>
        change gaussianPoly n (-x)+_ = -(gaussianPoly n x+_)
        rw [ih,show (-x)^(2*n+1) = -(x^(2*n+1)) by rw [pow_succ,pow_succ, pow_mul,neg_sq,← pow_mul]; ring]
        ring
    rw [neg_neg,odd] at h'
    rw [← abs_neg]
    convert h' using 2
    linear_combination -√π * Q_reflect x

#print axioms expPoly_error
#print axioms gaussianPoly_uniform
end FriendlyGaussian

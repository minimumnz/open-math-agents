import GaussianSeries
namespace FriendlyGaussian
open Real Set

/-- Integrals of (1+t²)^n on [0,a], evaluated by a scalar recurrence. -/
noncomputable def moment : Nat → ℝ → ℝ
  | 0, a => a
  | n+1, a => (a*(1+a^2)^(n+1)+2*((n:ℝ)+1)*moment n a)/(2*((n:ℝ)+1)+1)

private theorem moment_deriv (n : Nat) (a : ℝ) : HasDerivAt (moment n) ((1+a^2)^n) a := by
  induction n with
  | zero => rw [pow_zero]; exact hasDerivAt_id a
  | succ n ih =>
    have dh := (((hasDerivAt_id a).pow 2).const_add 1).pow (n+1)
    apply ((((hasDerivAt_id a).mul dh).add (ih.const_mul (2*((n:ℝ)+1)))).div_const _).congr_deriv
    simp only [Pi.pow_apply,id_eq,Nat.cast_add,Nat.cast_one,Nat.succ_sub_one,Nat.cast_ofNat,
      one_mul,mul_one,pow_succ]
    field_simp [show 2*((n:ℝ)+1)+1≠0 by positivity]
    ring

private theorem moment_zero (n : Nat) : moment n 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => change (0*_+_*moment n 0)/_=0; simp [ih]

/-- Integral of the truncated exponential divided by 1+t². The constant
term integrates to arctan; each higher term uses one polynomial moment. -/
noncomputable def angularPoly : Nat → ℝ → ℝ → ℝ
  | 0, _, a => arctan a
  | n+1, z, a => angularPoly n z a + (-z^2)^(n+1)/((n+1).factorial:ℝ)*moment n a

private theorem angularPoly_deriv (n : Nat) (z a : ℝ) :
    HasDerivAt (angularPoly n z) (expPoly (n+1) (z^2*(1+a^2))/(1+a^2)) a := by
  induction n with
  | zero => simpa [angularPoly,expPoly,one_div] using hasDerivAt_arctan a
  | succ n ih =>
    apply (ih.add ((moment_deriv n a).const_mul ((-z^2)^(n+1)/((n+1).factorial:ℝ)))).congr_deriv
    change _ = (expPoly (n+1) (z^2*(1+a^2))+(-(z^2*(1+a^2)))^(n+1)/_)/(1+a^2)
    rw [← neg_mul,mul_pow]
    have nonzero : 1+a^2≠0 := by positivity
    field_simp [nonzero,show ((n+1).factorial:ℝ)≠0 by positivity]
    ring

private theorem angularPoly_zero (n : Nat) (z : ℝ) : angularPoly n z 0=0 := by
  induction n with
  | zero => exact arctan_zero
  | succ n ih => change angularPoly n z 0+_*moment n 0=0; rw [ih,moment_zero]; ring

/-- Absolute error in the unnormalized angular integral for positive a.
The upper bound on the exponential argument is uniform on the entire path. -/
theorem angularPoly_error (n : Nat) {a z U : ℝ} (ha : 0≤a) (hU : z^2*(1+a^2)≤U) :
    |(Q z-F a z)*π-angularPoly n z a| ≤ a*U^(n+1)/(n+1).factorial := by
  let r (v : ℝ) := (Q z-F v z)*π-angularPoly n z v
  let d (v : ℝ) := (exp (-(z^2*(1+v^2)))-expPoly (n+1) (z^2*(1+v^2)))/(1+v^2)
  have dr (v : ℝ) : HasDerivAt r (d v) v := by
    apply ((((angular_derivative v z).const_sub (Q z)).mul_const π).sub (angularPoly_deriv n z v)).congr_deriv
    unfold d; rw [neg_mul]; field_simp [pi_pos.ne',show 1+v^2≠0 by positivity]
  have r0 : r 0=0 := by simp [r,F,angularPoly_zero]
  rcases eq_or_lt_of_le ha with rfl|ha'
  · change |r 0|≤_; rw [r0]; simp
  obtain ⟨v,hv,eq⟩ := exists_hasDerivAt_eq_slope r d ha'
    (fun v _ => (dr v).continuousAt.continuousWithinAt) (fun v _ => dr v)
  rw [r0,sub_zero,sub_zero,eq_div_iff ha'.ne'] at eq
  change |r a|≤_
  rw [← eq,abs_mul,abs_of_pos ha']; unfold d
  rw [abs_div,abs_of_pos (by positivity : 0<1+v^2)]
  have arg : z^2*(1+v^2)≤U := by
    apply le_trans _ hU
    exact mul_le_mul_of_nonneg_left (by linarith [pow_le_pow_left₀ hv.1.le hv.2.le 2]) (sq_nonneg _)
  have powBound := pow_le_pow_left₀ (show 0≤z^2*(1+v^2) by positivity) arg (n+1)
  have err := expPoly_error (n+1) (show 0≤z^2*(1+v^2) by positivity)
  have small := div_le_self (abs_nonneg (exp (-(z^2*(1+v^2)))-expPoly (n+1) (z^2*(1+v^2)))) (by nlinarith [sq_nonneg v] : 1≤1+v^2)
  calc _ ≤ (U^(n+1)/(n+1).factorial)*a := by
            apply mul_le_mul_of_nonneg_right _ ha'.le
            exact small.trans (err.trans (div_le_div_of_nonneg_right powBound (by positivity)))
       _ = _ := by ring

theorem angularPoly_uniform {b z : ℝ} (hb : 0<b) (h1 : b≤1) (hsize : (1-b)/b≤225)
    (hz : z^2/b≤9) :
    |(Q z-overlap b z)*π-angularPoly 59 z (aspect b)| ≤ 1/10^23 := by
  have sq : (aspect b)^2=(1-b)/b := sq_sqrt (div_nonneg (sub_nonneg.mpr h1) hb.le)
  have size : aspect b≤15 := by nlinarith [sqrt_nonneg ((1-b)/b)]
  have arg : z^2*(1+(aspect b)^2)≤9 := by
    rw [sq,show 1+(1-b)/b=1/b by field_simp; ring]; simpa [div_eq_mul_inv] using hz
  apply (angularPoly_error 59 (sqrt_nonneg _) arg).trans
  calc _ ≤ 15*(9:ℝ)^60/(60:Nat).factorial := by gcongr; exact size
       _ ≤ _ := by norm_num [Nat.factorial]

#print axioms angularPoly_uniform
end FriendlyGaussian

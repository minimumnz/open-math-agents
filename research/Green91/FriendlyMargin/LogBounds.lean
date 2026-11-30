import Mathlib
namespace FriendlyGaussian
open Real Set

/-- Polynomial for twice the inverse hyperbolic tangent. -/
noncomputable def logPoly : Nat → ℝ → ℝ
  | 0, _ => 0
  | n+1, u => logPoly n u + 2*u^(2*n+1)/(2*(n:ℝ)+1)

private theorem logPoly_deriv (n : Nat) {u : ℝ} (h : u^2≠1) :
    HasDerivAt (logPoly n) (2*(1-u^(2*n))/(1-u^2)) u := by
  induction n with
  | zero => simpa [logPoly] using hasDerivAt_const u (0:ℝ)
  | succ n ih =>
    have d := ((((hasDerivAt_id u).pow (2*n+1)).const_mul 2).div_const (2*(n:ℝ)+1))
    apply (ih.add d).congr_deriv
    simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,id_eq,mul_one]
    rw [show 2*(n+1)=2*n+2 by omega,pow_add]
    field_simp [show 2*(n:ℝ)+1≠0 by positivity,sub_ne_zero.mpr h.symm]
    ring

private theorem logPoly_zero (n : Nat) : logPoly n 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => change logPoly n 0+_=0; simp [ih]

theorem unit_log_bound {x : ℝ} (hx : 1≤x) (hx' : x≤2) :
    |log x-logPoly 40 ((x-1)/(x+1))| ≤ 1/10^38 := by
  let u := (x-1)/(x+1)
  have xp : 0<x+1 := by linarith
  have u0 : 0≤u := div_nonneg (sub_nonneg.mpr hx) xp.le
  have u1 : u≤1/3 := (div_le_iff₀ xp).mpr (by linarith)
  let r (t : ℝ) := log (1+t)-log (1-t)-logPoly 40 t
  let d (t : ℝ) := 2*t^80/(1-t^2)
  have dr (t : ℝ) (ht : t∈Icc 0 u) : HasDerivAt r (d t) t := by
    have bound := ht.2.trans u1
    have sq := pow_le_pow_left₀ ht.1 bound 2
    have pos : 0<1-t^2 := by linarith
    have a := ((hasDerivAt_id t).const_add 1).log (by dsimp; linarith [ht.1])
    have b := ((hasDerivAt_id t).const_sub 1).log (by dsimp; linarith)
    apply ((a.sub b).sub (logPoly_deriv 40 (by linarith : t^2≠1))).congr_deriv
    dsimp [d]; field_simp [pos.ne',show 1+t≠0 by linarith [ht.1],show 1-t≠0 by linarith]
    ring
  have r0 : r 0=0 := by simp [r,logPoly_zero]
  have eq : r u=log x-logPoly 40 u := by
    unfold r
    rw [← log_div (by linarith : 1+u≠0) (by linarith : 1-u≠0)]
    have den : 1-u≠0 := by linarith
    have ratio : (1+u)/(1-u)=x := (div_eq_iff den).mpr (by dsimp [u]; field_simp; ring)
    rw [ratio]
  change |log x-logPoly 40 u| ≤ _
  rw [← eq]
  rcases eq_or_lt_of_le u0 with h|hu
  · rw [← h,r0]; norm_num
  obtain ⟨v,hv,e⟩ := exists_hasDerivAt_eq_slope r d hu
    (fun v h => (dr v h).continuousAt.continuousWithinAt) (fun v h => dr v ⟨h.1.le,h.2.le⟩)
  rw [r0,sub_zero,sub_zero,eq_div_iff hu.ne'] at e
  have v1 := hv.2.le.trans u1
  have sq := pow_le_pow_left₀ hv.1.le v1 2
  have den : (8/9:ℝ)≤1-v^2 := by linarith
  have upper : d v ≤ 2*(1/3:ℝ)^80/(8/9) := by
    apply div_le_div₀ (by positivity) _ (by norm_num) den
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.1.le v1 80) (by norm_num)
  have nonneg : 0≤d v := div_nonneg (by positivity) (by linarith)
  rw [← e,abs_mul,abs_of_nonneg nonneg,abs_of_pos hu]
  exact (mul_le_mul upper u1 hu.le (by positivity)).trans (by norm_num)

#print axioms unit_log_bound
end FriendlyGaussian

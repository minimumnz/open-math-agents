import BSDFermatGenericCover

/-! Exact Frobenius polynomial arithmetic for the reduction of the double
cover at five. The power traces distinguish the residual quartic from the
supersingular elliptic factors over every finite constant extension. -/
namespace BSDFermatCoverFrobenius
open Polynomial
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

noncomputable def curvePoly : ℤ[X] := (X^2+5)^2*(X^4-2*X^2+25)

/-- Newton's identities for the first four point counts determine the
four free coefficients of the genus-four reciprocal polynomial. -/
theorem reconstruct {a b c d : ℤ}
    (n1 : (6:ℤ)=1+5+a)
    (n2 : (42:ℤ)=1+5^2-(a^2-2*b))
    (n3 : (126:ℤ)=1+5^3-(-a^3+3*a*b-3*c))
    (n4 : (618:ℤ)=1+5^4-(a^4-4*a^2*b+4*a*c+2*b^2-4*d)) :
    X^8+C a*X^7+C b*X^6+C c*X^5+C d*X^4+C (5*c)*X^3+
      C (25*b)*X^2+C (125*a)*X+625=curvePoly := by
  obtain rfl : a=0 := by omega
  obtain rfl : b=8 := by norm_num at n2; omega
  obtain rfl : c=0 := by norm_num at n3; omega
  obtain rfl : d=30 := by norm_num at n4; omega
  unfold curvePoly; norm_num; ring

/-- Once the two elliptic quotients are split off, the reciprocal quartic
has two undetermined coefficients. Counts over F5 and F25 suffice. -/
theorem reconstruct_from_quotients {a b : ℤ}
    (n1 : (6:ℤ)=1+5+a)
    (n2 : (42:ℤ)=1+5^2-(a^2-2*(b+10))) :
    (X^2+5)^2*(X^4+C a*X^3+C b*X^2+C (5*a)*X+25)=curvePoly := by
  obtain rfl : a=0 := by omega
  obtain rfl : b= -2 := by norm_num at n2; omega
  unfold curvePoly; simp only [mul_zero,map_zero,map_neg,map_ofNat,zero_mul,add_zero]; ring

/-- Power sums of the two roots of z² − 2z + 25. -/
def trace : ℕ → ℤ
  | 0 => 2
  | 1 => 2
  | n+2 => 2*trace (n+1)-25*trace n

theorem trace_mod (n : ℕ) : (trace (n+1):ZMod 5)=(2:ZMod 5)^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [trace]; push_cast
    rw [show (25:ZMod 5)=0 by decide,zero_mul,sub_zero,ih,pow_succ _ (n+1),mul_comm]

theorem trace_unit {n : ℕ} (hn : 0<n) : ¬ (5:ℤ) ∣ trace n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro h
  have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  rw [trace_mod] at H
  exact (pow_ne_zero _ (by decide : (2:ZMod 5)≠0)) H

theorem power_sum {K : Type*} [Field K] [CharZero K] {z u : K} (h : z+u=2) (p : z*u=25) (n : ℕ) :
    (trace n:K)=z^n+u^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [trace]; ring
  | one => simpa [trace] using h.symm
  | more n h0 h1 =>
    rw [trace]; push_cast; rw [h0,h1,←h,←p]; ring

theorem separate_powers {K : Type*} [Field K] [CharZero K] {a b : K}
    (ha : a^2= -5) (hb : b^4-2*b^2+25=0) {n : ℕ} (hn : 0<n) : a^n≠b^n := by
  intro same
  let z := b^2
  let u := 2-z
  have hzu : z*u=25 := by dsimp [z,u]; linear_combination -hb
  have e : z^n=(-5:K)^n := by rw [←ha,show z^n=(b^n)^2 by dsimp [z]; ring,←same]; ring
  have p := congrArg (fun x : K ↦ x^n) hzu
  simp only [mul_pow,e,show (25:K)=(-5)^2 by norm_num] at p
  have up : u^n=(-5:K)^n := mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) (p.trans (by rw [sq,mul_pow]))
  have S := power_sum (show z+u=2 by dsimp [u]; ring) hzu n
  rw [e,up] at S
  have Z : trace n=(-5:ℤ)^n+(-5:ℤ)^n := by exact_mod_cast S
  apply trace_unit hn
  rw [Z]; exact dvd_add (dvd_pow (by decide : (5:ℤ) ∣ -5) hn.ne') (dvd_pow (by decide : (5:ℤ) ∣ -5) hn.ne')

private theorem trace_not_multiple {n : ℕ} (hn : 0<n) (s : ℤ) :
    trace n ≠ s*5^n := by
  intro eq
  exact trace_unit hn (eq ▸ dvd_mul_of_dvd_right (dvd_pow_self (5:ℤ) hn.ne') s)

noncomputable def oddFactor (n : ℕ) : ℚ[X] := 1+C ((trace n:ℚ)/5^n)*X^2+X^4
noncomputable def evenFactor (h : ℕ) : ℚ[X] := 1-C ((trace h:ℚ)/(-5)^h)*X+X^2

/-- Use z=5^n T, so the central point has z=1. -/
noncomputable def oddL (n : ℕ) : ℚ[X] := (1-X^2)^4*(oddFactor n)^2
noncomputable def evenL (h : ℕ) : ℚ[X] := (1-X)^8*(evenFactor h)^4

theorem odd_order {n : ℕ} (hn : 0<n) : rootMultiplicity 1 (oddL n)=4 := by
  have v : (oddFactor n).eval 1≠0 := by
    simp [oddFactor]
    intro e
    have h : (trace n:ℚ)/5^n= -2 := by linarith
    have q := (div_eq_iff (by positivity)).mp h
    apply trace_not_multiple hn (-2)
    exact_mod_cast q
  let f := (1+X)^4*(oddFactor n)^2
  have nf : f.eval 1≠0 := by dsimp [f]; simpa using pow_ne_zero 2 v
  have f0 : f≠0 := by intro e; simp [e] at nf
  have eq : oddL n=f*(X-C 1)^4 := by unfold oddL; dsimp [f]; simp; ring
  rw [eq,rootMultiplicity_mul_X_sub_C_pow f0,rootMultiplicity_eq_zero nf,zero_add]

theorem even_order {h : ℕ} (hp : 0<h) : rootMultiplicity 1 (evenL h)=8 := by
  have v : (evenFactor h).eval 1≠0 := by
    simp [evenFactor]
    intro e
    have q : (trace h:ℚ)/(-5)^h=2 := by linarith
    have b := (div_eq_iff (by norm_num)).mp q
    have z : trace h=2*(-5:ℤ)^h := by exact_mod_cast b
    exact trace_unit hp (z ▸ dvd_mul_of_dvd_right (dvd_pow (by decide : (5:ℤ)∣-5) hp.ne') 2)
  have nf : ((evenFactor h)^4).eval 1≠0 := by simpa using pow_ne_zero 4 v
  have f0 : (evenFactor h)^4≠0 := by intro e; simp [e] at nf
  rw [show evenL h=(evenFactor h)^4*(X-C 1)^8 by unfold evenL; simp; ring,
    rootMultiplicity_mul_X_sub_C_pow f0,rootMultiplicity_eq_zero nf,zero_add]

end BSDFermatCoverFrobenius

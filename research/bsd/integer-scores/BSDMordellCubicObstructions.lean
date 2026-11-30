import BSDMordellExceptionalCubes

/-! Local obstructions to the nontrivial cubic descent classes on the
exceptional Mordell curves. All finite residue checks are made in the kernel. -/
namespace BSDMordellCubicObstructions
open BSDMordellCubicLift

/-- Coefficient of √d in (A + C√d)(u + v√d)³. -/
def coeff {R : Type*} [CommRing R] (d A C u v : R) : R :=
  C*u^3+3*A*u^2*v+3*C*d*u*v^2+A*d*v^3

theorem coeff_scale {R : Type*} [CommRing R] (d A C t u v : R) :
    coeff d A C (t*u) (t*v)=t^3*coeff d A C u v := by unfold coeff; ring

private theorem no_integral {d A C h p : ℤ} (hp : 1<p)
    (localStep : ∀ u v w : ℤ, coeff d A C u v=h*d*w^3 → p∣u ∧ p∣v ∧ p∣w)
    (u v w : ℤ) (hw : w≠0) : coeff d A C u v≠h*d*w^3 := by
  intro he
  induction H : w.natAbs using Nat.strong_induction_on generalizing u v w with
  | h n ih =>
    obtain ⟨⟨a,ha⟩,⟨c,hc⟩,⟨z,hz⟩⟩ := localStep u v w he
    have hpn : p≠0 := by omega
    have hzn : z≠0 := by rintro rfl; simp [hz] at hw
    have hs : z.natAbs<n := by
      rw [←H,hz,Int.natAbs_mul]
      have ha : 1<p.natAbs := by omega
      have hb : 0<z.natAbs := Int.natAbs_pos.mpr hzn
      nlinarith only [Nat.mul_lt_mul_of_pos_right ha hb]
    apply ih _ hs a c z hzn
    · rw [ha,hc,hz,coeff_scale,mul_pow] at he
      apply mul_left_cancel₀ (pow_ne_zero 3 hpn)
      linear_combination he
    · rfl

/-- Homogenize a rational solution, then divide by p as long as all three
coordinates are divisible by it. -/
theorem no_rational {d A C h p : ℤ} (hp : 1<p)
    (H : ∀ u v w : ℤ, coeff d A C u v=h*d*w^3 → p∣u ∧ p∣v ∧ p∣w) :
    ∀ u v : ℚ, coeff (d:ℚ) A C u v ≠ h*d := by
  intro u v he
  let w : ℤ := (u.den:ℤ)*v.den
  have hw : w≠0 := mul_ne_zero (by exact_mod_cast u.den_ne_zero) (by exact_mod_cast v.den_ne_zero)
  let a : ℤ := u.num*v.den
  let c : ℤ := v.num*u.den
  have hu : (a:ℚ)=(w:ℚ)*u := by
    unfold a w; push_cast; rw [←Rat.mul_den_eq_num]; ring
  have hv : (c:ℚ)=(w:ℚ)*v := by
    unfold c w; push_cast; rw [←Rat.mul_den_eq_num]; ring
  apply no_integral hp H a c w hw
  have HH : coeff (d:ℚ) A C (a:ℚ) (c:ℚ)=(h:ℚ)*d*(w:ℚ)^3 := by
    rw [hu,hv,coeff_scale,he]; ring
  unfold coeff at HH ⊢
  exact_mod_cast HH

/-- Lift a finite divisibility test to all integer coordinates. -/
private theorem local_of_check {d A C h : ℤ} {p m : ℕ} [NeZero m] [NeZero p] (hpm : p∣m)
    (check : ∀ u v w : ZMod m, coeff (d:ZMod m) A C u v=h*d*w^3 →
      (ZMod.castHom hpm (ZMod p)) u=0 ∧ (ZMod.castHom hpm (ZMod p)) v=0 ∧
      (ZMod.castHom hpm (ZMod p)) w=0) :
    ∀ u v w : ℤ, coeff d A C u v=h*d*w^3 → (p:ℤ)∣u ∧ (p:ℤ)∣v ∧ (p:ℤ)∣w := by
  intro u v w e
  have he : coeff (d:ZMod m) A C u v=(h:ZMod m)*d*(w:ZMod m)^3 := by
    unfold coeff at e ⊢; exact_mod_cast congrArg (Int.castRingHom (ZMod m)) e
  have H := check _ _ _ he
  simpa only [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd] using H

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem real_61 (u v : ℚ) : coeff 61 39 (-5) u v≠2*61 := by
  apply no_rational (p:=2) (d:=61) (A:=39) (C:=-5) (h:=2) (by decide) _ u v
  apply local_of_check (m:=16) (by decide)
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem real_111 (u v : ℚ) : coeff 111 295 28 u v≠1*111 := by
  apply no_rational (p:=3) (d:=111) (A:=295) (C:=28) (h:=1) (by decide) _ u v
  apply local_of_check (m:=27) (by decide)
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem imaginary_neg183 (u v : ℚ) : coeff (-183) 29 1 u v≠4*(-183) := by
  apply no_rational (p:=3) (d:= -183) (A:=29) (C:=1) (h:=4) (by decide) _ u v
  apply local_of_check (m:=27) (by decide)
  decide +kernel

end BSDMordellCubicObstructions

import BSDPrimeDescent

/-! Two-isogeny descent on the positive-sign companion of the prime-pair curves. -/
namespace BSDSemiprimeDual
open BSDQuarticDescent BSDCongruentDescent

private theorem no_factor {p d D : ℕ} (hp : p.Prime) (h3 : p%4=3) (hD : ¬p∣D)
    (hd : d∣p*D) (H : PrimitiveQuartic d ((p*D)^2/d)) : ¬p∣d := by
  rintro ⟨m,hm⟩
  obtain ⟨b,hb⟩ := hd
  rw [hm] at hb
  have hmD : m*b=D := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hb]; ring)
  have hmp : ¬p∣m := fun h ↦ hD (hmD ▸ dvd_mul_of_dvd_left h b)
  have hbp : ¬p∣b := fun h ↦ hD (hmD ▸ dvd_mul_of_dvd_right h m)
  have hpos : 0<d := Nat.pos_of_dvd_of_pos ⟨b,by simpa [hm] using hb⟩ (Nat.mul_pos hp.pos (by
    by_contra! h; exact hD (by simp [show D=0 by omega])))
  have hquot : (p*D)^2/d=d*b^2 := by
    rw [show p*D=d*b by simpa [hm] using hb,show (d*b)^2=(d*b^2)*d by ring,Nat.mul_div_cancel _ hpos]
  rw [hquot,hm,Nat.mul_comm p m] at H
  exact BSDPrimeDescent.prime_class_obstruction hp h3 hmp hbp H

private theorem nonsquare_two {p : ℕ} [Fact p.Prime] (hp : p%8=3) {u w : ZMod p}
    (hw : w^2=2*u^2) : u=0 ∧ w=0 := by
  have hu : u=0 := by
    by_contra h
    have hh : IsSquare (2:ZMod p) := ⟨w/u,by rw [← sq]; field_simp; linear_combination -hw⟩
    have := (ZMod.exists_sq_eq_two_iff (by omega : p≠2)).mp hh; omega
  exact ⟨hu,by simpa [hu] using hw⟩

private theorem no_two {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hp : p%8=3) (hne : p≠q) :
    ¬PrimitiveQuartic 2 (2*(p*q)^2) := by
  rintro ⟨u,v,w,hc,hw⟩
  have H : (w:ZMod p)^2=2*((u:ZMod p)^2)^2 := by
    simpa [← pow_mul] using congrArg (Nat.cast : ℕ → ZMod p) hw
  obtain ⟨hu,hw'⟩ := nonsquare_two hp H
  obtain ⟨a,ha⟩ := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hu : (u:ZMod p)=0)
  obtain ⟨s,hs⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hw'
  have hh : s^2=2*p^2*a^4+2*q^2*v^4 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos ip.out.pos 2)
    rw [ha,hs] at hw; linear_combination hw
  have hz : (s:ZMod p)^2=2*((q:ZMod p)*v^2)^2 := by
    simpa [mul_pow,← pow_mul,mul_assoc] using congrArg (Nat.cast : ℕ → ZMod p) hh
  have hv := (nonsquare_two hp hz).1
  have hv0 : (v:ZMod p)=0 := by simpa [ZMod.prime_ne_zero p q hne] using hv
  exact ip.out.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd ⟨a,ha⟩ ((ZMod.natCast_eq_zero_iff _ _).mp hv0))

theorem dual {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hne : p≠q) (hp : p%8=3) (hq : q%8=3) :
    CoversDual (p*q) {1} := by
  have : Fact p.Prime := ⟨ip⟩
  have : Fact q.Prime := ⟨iq⟩
  refine ⟨by simp,?_⟩
  intro x y hx he
  obtain ⟨d,_,hd,H,t,_,ht⟩ := dual_x_cover (p*q) (Nat.mul_ne_zero ip.ne_zero iq.ne_zero) hx he
  have no {a b : ℕ} (ia : a.Prime) (ib : b.Prime) (hab : a≠b) (ha : a%8=3) : ¬a∣2*b :=
    fun h ↦ (ia.dvd_mul.mp h).elim (fun hh ↦ (show a≠2 by omega) ((Nat.prime_dvd_prime_iff_eq ia Nat.prime_two).mp hh))
      (fun hh ↦ hab ((Nat.prime_dvd_prime_iff_eq ia ib).mp hh))
  have hpd := no_factor ip (by omega) (no ip iq hne hp) (d:=d) (by convert hd using 1; ring)
    (by convert H using 3; ring)
  have hqd := no_factor iq (by omega) (no iq ip hne.symm hq) (d:=d) (by convert hd using 1; ring)
    (by convert H using 3; ring)
  have hd2 : d∣2 := by
    have cp := (ip.coprime_iff_not_dvd.mpr hpd).symm
    have cq := (iq.coprime_iff_not_dvd.mpr hqd).symm
    exact cq.dvd_mul_left.mp (cp.dvd_mul_left.mp (by convert hd using 1; ring : d∣p*(q*2)))
  rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with e|e <;> subst d
  · exact ⟨1,by simp,t,ht⟩
  · have hh : (2*(p*q))^2/2=2*(p*q)^2 := by rw [mul_pow]; omega
    exact (no_two hp hne (hh ▸ H)).elim
end BSDSemiprimeDual

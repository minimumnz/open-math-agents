import BSDCongruentDescent
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Local obstructions and ranks in prime congruent-number twist families. -/

namespace BSDPrimeDescent

open BSDQuarticDescent BSDRankSampling

private theorem divisors_twice_prime {p d : ℕ} (hp : p.Prime) (hd : d ∣ 2*p) :
    d=1 ∨ d=2 ∨ d=p ∨ d=2*p := by
  by_cases h2 : 2 ∣ d
  · obtain ⟨a,rfl⟩ := h2
    have ha : a ∣ p := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hd)
    rcases (Nat.dvd_prime hp).mp ha with rfl|rfl <;> simp
  · have hc : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    rcases (Nat.dvd_prime hp).mp (hc.dvd_mul_left.mp hd) with rfl|rfl <;> simp

private theorem factor_divides_sum {p m c u v w : ℕ} (hp : p.Prime) (hm : ¬p ∣ m)
    (hw : w^2 = (m*p)*u^4 + (m*p*c)*v^4) : p ∣ u^4+c*v^4 := by
  have hh : w^2 = p*(m*(u^4+c*v^4)) := by rw [hw]; ring
  have hpw := hp.dvd_of_dvd_pow (hh ▸ dvd_mul_right p _)
  obtain ⟨s,hs⟩ := hpw
  have hcancel : p*s^2=m*(u^4+c*v^4) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← hh,hs]; ring
  exact (hp.dvd_mul.mp (hcancel ▸ dvd_mul_right p _)).resolve_left hm

private theorem no_prime_class {p m b : ℕ} (hp : p.Prime) (hr : p % 4=3)
    (hm : ¬p ∣ m) (hb : ¬p ∣ b) : ¬PrimitiveQuartic (m*p) (m*p*b^2) := by
  rintro ⟨u,v,w,huv,hw⟩
  have : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (factor_divides_sum hp hm hw)
  push_cast at hz
  have hb0 : (b:ZMod p) ≠ 0 := fun h ↦ hb ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hv0 : (v:ZMod p)=0 := by
    by_contra hv
    have hden := mul_ne_zero hb0 (pow_ne_zero 2 hv)
    have hroot : ((u:ZMod p)^2/(b*v^2))^2 = -1 := by
      field_simp
      linear_combination hz
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one hroot) hr
  rw [hv0] at hz
  have hu0 : (u:ZMod p)=0 := by simpa using hz
  exact hp.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hu0)
    ((ZMod.natCast_eq_zero_iff _ _).mp hv0))

private theorem nonsquare_two_forces_zero {p u w : ℕ} [Fact p.Prime]
    (hn : ¬IsSquare (2:ZMod p)) (h : (w:ZMod p)^2=2*(u:ZMod p)^4) : p ∣ u ∧ p ∣ w := by
  have hu : (u:ZMod p)=0 := by
    by_contra hu
    apply hn
    refine ⟨w/(u:ZMod p)^2,?_⟩
    rw [← sq]
    field_simp
    linear_combination -h
  have hw : (w:ZMod p)=0 := by simpa [hu] using h
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hu,(ZMod.natCast_eq_zero_iff _ _).mp hw⟩

private theorem no_two_class {p : ℕ} (hp : p.Prime) (hr : p%8=3 ∨ p%8=5) :
    ¬PrimitiveQuartic 2 (2*p^2) := by
  rintro ⟨u,v,w,huv,hw⟩
  have : Fact p.Prime := ⟨hp⟩
  have hn : ¬IsSquare (2:ZMod p) := fun h ↦ by
    have := (ZMod.exists_sq_eq_two_iff (by omega : p≠2)).mp h
    omega
  have hw0 : (w:ZMod p)^2=2*(u:ZMod p)^4 := by
    simpa using congrArg (Nat.cast : ℕ → ZMod p) hw
  obtain ⟨hu,hw'⟩ := nonsquare_two_forces_zero hn hw0
  obtain ⟨a,ha⟩ := hu
  obtain ⟨s,hs⟩ := hw'
  have hc : s^2 = 2*p^2*a^4+2*v^4 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    rw [ha,hs] at hw
    linear_combination hw
  have hc0 : (s:ZMod p)^2=2*(v:ZMod p)^4 := by
    simpa using congrArg (Nat.cast : ℕ → ZMod p) hc
  have hv := (nonsquare_two_forces_zero hn hc0).1
  exact hp.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd ⟨a,ha⟩ hv)

private theorem not_dvd_one_two_four {p : ℕ} (hp : p.Prime) (h : p≠2) :
    (¬p ∣ 1) ∧ (¬p ∣ 2) ∧ (¬p ∣ 4) := by
  have h2 : ¬p ∣ 2 := fun hh ↦ h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  exact ⟨hp.not_dvd_one,h2,fun hh ↦ h2 (hp.dvd_of_dvd_pow (show p ∣ 2^2 from hh))⟩

/-- For all primes p = 3 modulo 8 the nonzero abscissas of the dual
congruent-number curve are squares. For p = 7 modulo 8 only 1 and 2 survive. -/
theorem dual_three_mod_four {p : ℕ} (hp : p.Prime) (hr : p%4=3) {x y : ℚ} (hx : x≠0)
    (he : y^2=x^3+((2*p:ℕ):ℚ)^2*x) :
    ∃ t : ℚ, x=t^2 ∨ (p%8=7 ∧ x=2*t^2) := by
  obtain ⟨d,_,hd,hcov,t,_,hte⟩ := dual_x_cover p hp.ne_zero hx he
  obtain ⟨h1,h2,_⟩ := not_dvd_one_two_four hp (by omega)
  refine ⟨t,?_⟩
  rcases divisors_twice_prime hp hd with heq|heq|heq|heq <;> subst d
  · left; simpa using hte
  · have hd : (2*p)^2/2=2*p^2 := by rw [mul_pow]; omega
    rw [hd] at hcov
    have h7 : p%8=7 := by
      by_contra hh; exact no_two_class hp (Or.inl (by omega)) hcov
    exact Or.inr ⟨h7,by simpa using hte⟩
  · have hd : (2*p)^2/p=4*p := by
      rw [show (2*p)^2=4*p*p by ring,Nat.mul_div_cancel _ hp.pos]
    rw [hd] at hcov
    apply False.elim
    exact no_prime_class (m:=1) (b:=2) hp hr h1 h2 (by simpa [mul_comm] using hcov)
  · have hd : (2*p)^2/(2*p)=2*p := by rw [pow_two,Nat.mul_div_cancel _ (Nat.mul_pos (by decide) hp.pos)]
    rw [hd] at hcov
    exact (no_prime_class (m:=2) (b:=1) hp hr h2 h1 (by simpa using hcov)).elim

private theorem no_twice_prime_five {p : ℕ} (hp : p.Prime) (hr : p%8=5) :
    ¬PrimitiveQuartic (2*p) (2*p) := by
  rintro ⟨u,v,w,huv,hw⟩
  have : Fact p.Prime := ⟨hp⟩
  have h2 := (not_dvd_one_two_four hp (by omega)).2.1
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr
    (factor_divides_sum (c:=1) hp h2 (by simpa using hw))
  push_cast at hz
  simp only [one_mul] at hz
  have hv : (v:ZMod p)=0 := by
    by_contra hv
    let z : ZMod p := (u:ZMod p)/v
    have h4 : z^4 = -1 := by dsimp [z]; field_simp; linear_combination hz
    have h8 : z^8 = 1 := by rw [show (8:ℕ)=4*2 by decide,pow_mul,h4]; norm_num
    have hz0 : z≠0 := by intro he; simp [he] at h4
    have hpow := ZMod.pow_card_sub_one_eq_one hz0
    rw [show p-1=8*(p/8)+4 by omega,pow_add,pow_mul,h8,h4] at hpow
    have hne : (2:ZMod p) ≠ 0 := by exact_mod_cast fun (h : ((2:ℕ):ZMod p) = 0) ↦ h2 ((ZMod.natCast_eq_zero_iff _ _).mp h)
    apply hne
    linear_combination -hpow
  have hu : (u:ZMod p)=0 := by simpa [hv] using hz
  exact hp.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hu)
    ((ZMod.natCast_eq_zero_iff _ _).mp hv))

/-- The two possible dual square classes when p equals 5 modulo 8. -/
theorem dual_five_mod_eight {p : ℕ} (hp : p.Prime) (hr : p%8=5) {x y : ℚ} (hx : x≠0)
    (he : y^2=x^3+((2*p:ℕ):ℚ)^2*x) : ∃ t : ℚ, x=t^2 ∨ x=p*t^2 := by
  obtain ⟨d,_,hd,hcov,t,_,hte⟩ := dual_x_cover p hp.ne_zero hx he
  refine ⟨t,?_⟩
  rcases divisors_twice_prime hp hd with hh|hh|hh|hh <;> subst d
  · exact Or.inl (by simpa using hte)
  · have hh : (2*p)^2/2=2*p^2 := by rw [mul_pow]; omega
    exact (no_two_class hp (Or.inr hr) (hh ▸ hcov)).elim
  · exact Or.inr hte
  · have hh : (2*p)^2/(2*p)=2*p := by rw [pow_two,Nat.mul_div_cancel _ (Nat.mul_pos (by decide) hp.pos)]
    rw [hh] at hcov
    exact (no_twice_prime_five hp hr hcov).elim

private theorem prime_divisors_card {p : ℕ} (hp : p.Prime) : p.divisors.card=2 := by
  have h : p.divisors = {1,p} := by
    ext d
    simp [Nat.mem_divisors,hp.ne_zero,Nat.dvd_prime hp]
  rw [h,Finset.card_pair hp.ne_one.symm]

private theorem prime_nonsquare {p : ℕ} (hp : p.Prime) : ¬IsSquare (p:ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  exact hp.not_isSquare

/-- The rational rank is zero on every prime congruent-number curve in the
class 3 modulo 8. -/
theorem rank_zero_prime_three {p : ℕ} (hp : p.Prime) (hr : p%8=3) :
    Module.finrank ℤ (congruentCurve p).Point=0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hS : BSDCongruentDescent.CoversDual p {1} := by
    refine ⟨by simp,?_⟩
    intro x y hx he
    obtain ⟨t,ht⟩ := dual_three_mod_four hp (by omega) hx he
    refine ⟨1,by simp,t,?_⟩
    rcases ht with ht|⟨h7,_⟩
    · simpa using ht
    · omega
  have h := BSDCongruentDescent.rank_bound_of_dual_classes p (prime_nonsquare hp) hS
  rw [Finset.card_singleton,prime_divisors_card hp] at h
  exact Nat.eq_zero_of_le_zero ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (by omega : 2^Module.finrank ℤ (congruentCurve p).Point ≤ 2^0))

/-- Rational rank is at most one for every prime p = 5 or 7 modulo 8. -/
theorem rank_le_one_prime_five_seven {p : ℕ} (hp : p.Prime) (hr : p%8=5 ∨ p%8=7) :
    Module.finrank ℤ (congruentCurve p).Point ≤ 1 := by
  let k := if p%8=5 then p else 2
  have : NeZero p := ⟨hp.ne_zero⟩
  have hS : BSDCongruentDescent.CoversDual p {1,k} := by
    refine ⟨by simp,?_⟩
    intro x y hx he
    have h : ∃ t : ℚ, x=t^2 ∨ x=k*t^2 := by
      rcases hr with h5|h7
      · simpa [k,h5] using dual_five_mod_eight hp h5 hx he
      · obtain ⟨t,ht⟩ := dual_three_mod_four hp (by omega) hx he
        exact ⟨t,by simpa [k,h7] using ht⟩
    obtain ⟨t,ht|ht⟩ := h
    · exact ⟨1,by simp,t,by simpa using ht⟩
    · exact ⟨k,by simp,t,ht⟩
  have h := BSDCongruentDescent.rank_bound_of_dual_classes p (prime_nonsquare hp) hS
  have hk : 1 ≠ k := by dsimp [k]; split <;> omega
  rw [Finset.card_pair hk,prime_divisors_card hp] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (by omega : 2^Module.finrank ℤ (congruentCurve p).Point ≤ 2^1)

alias prime_class_obstruction := no_prime_class

end BSDPrimeDescent

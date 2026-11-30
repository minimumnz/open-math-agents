import BSDSemiprimeDual
import BSDRankTwoDescent

/-! The two-descent gives rational rank zero at distinct prime factors 3 modulo 8. -/
namespace BSDSemiprimeRank
open BSDCongruentDescent BSDQuarticDescent BSDRankSampling

private theorem divisors {d p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hd : d∣p*q) :
    d=1 ∨ d=p ∨ d=q ∨ d=p*q := by
  by_cases h : p∣d
  · obtain ⟨a,ha⟩ := h
    rw [ha] at hd
    obtain e|e := (Nat.dvd_prime iq).mp (Nat.dvd_of_mul_dvd_mul_left ip.pos hd)
    · simp [ha,e]
    · simp [ha,e]
  · obtain e|e := (Nat.dvd_prime iq).mp ((ip.coprime_iff_not_dvd.mpr h).symm.dvd_mul_left.mp hd)
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))

private theorem quartic16 (a : ZMod 16) (ha : a.val%8=3 ∨ a.val%8=5)
    (u v w : ZMod 16) (h : w^2=a*u^4-a*9*v^4) : u.val%2=0 ∧ v.val%2=0 := by
  have four : ∀ x : ZMod 16, x^4=if x.val%2=0 then 0 else 1 := by decide +kernel
  rw [four u,four v] at h
  by_cases hu : u.val%2=0 <;> by_cases hv : v.val%2=0 <;> simp only [hu,hv,if_true,if_false] at h
  · exact ⟨hu,hv⟩
  all_goals exfalso; revert h; clear hu hv u v; revert w; generalize a=V at ha ⊢; revert ha; revert V; decide +kernel

private theorem obstruction {p q : ℕ} (hp : p%8=3) (hq : q%8=3) {d : ℤ} (hd : d=p ∨ d= -(p:ℤ))
    {x y t : ℚ} (hx : x≠0) (he : y^2=x^3-((p*q:ℕ):ℚ)^2*x) (ht : x=d*t^2) : False := by
  let b := -d*(q:ℤ)^2
  have hb : d*b= -((p*q:ℕ):ℤ)^2 := by rcases hd with e|e <;> rw [e] <;> dsimp [b] <;> rw [e] <;> ring
  have hq2 : (q:ZMod 16)^2=9 := by
    have h : ∀ v : ZMod 16, v.val%8=3 → v^2=9 := by decide +kernel
    apply h; rw [ZMod.val_natCast]; omega
  have hdm : (d:ZMod 16).val%8=3 ∨ (d:ZMod 16).val%8=5 := by
    have hval := ZMod.val_intCast (n:=16) d
    rcases hd with e|e <;> rw [e] at hval ⊢ <;> omega
  have hquart (u v w : ZMod 16) (h : w^2=d*u^4+b*v^4) := quartic16 (d:ZMod 16) hdm u v w (by
    dsimp [b] at h; push_cast at h; rw [hq2] at h; linear_combination h)
  have hd0 : (d:ℚ)≠0 := fun e ↦ hx (by simp [ht,e])
  have ht0 : t≠0 := fun e ↦ hx (by simp [ht,e])
  have hab : (d:ℚ)*b= -((p*q:ℕ):ℚ)^2 := by exact_mod_cast hb
  apply BSDRankTwoDescent.rational_quartic_obstruction d b hquart t (y/(d*t))
  rw [ht] at he
  field_simp [hd0,ht0]; linear_combination he-(d:ℚ)*t^2*hab

private theorem classes {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hp : p%8=3) (hq : q%8=3)
    (x y : ℚ) (hx : x≠0) (he : y^2=x^3-((p*q:ℕ):ℚ)^2*x) :
    ∃ d ∈ ({1,-1,((p*q:ℕ):ℤ),-((p*q:ℕ):ℤ)}:Finset ℤ), ∃ t : ℚ, x=d*t^2 := by
  obtain ⟨d,hs,hd,t,_,ht⟩ := x_class_supported (y:=y) (C:= -((p*q:ℕ):ℤ)^2) hx (by push_cast; push_cast at he; linear_combination he)
  have hd' := (hs.dvd_pow_iff_dvd (by decide : 2≠0)).mp (dvd_neg.mp hd)
  have hh : d.natAbs∣p*q := Int.natAbs_dvd_natAbs.mpr hd'
  have sign (n : ℕ) (h : d.natAbs=n) : d=(n:ℤ) ∨ d= -(n:ℤ) := by omega
  rcases divisors ip iq hh with h|h|h|h
  · exact ⟨d,by rcases sign 1 h with e|e <;> simp [e],t,ht⟩
  · exact (obstruction hp hq (sign p h) hx he ht).elim
  · exact (obstruction hq hp (sign q h) hx (by simpa only [Nat.mul_comm q p] using he) ht).elim
  · exact ⟨d,by rcases sign (p*q) h with e|e <;> simp [e],t,ht⟩

theorem rank_zero {p q : ℕ} (ip : p.Prime) (iq : q.Prime) (hne : p≠q) (hp : p%8=3) (hq : q%8=3) :
    Module.finrank ℤ (congruentCurve (p*q)).Point=0 := by
  have : NeZero (p*q) := ⟨Nat.mul_ne_zero ip.ne_zero iq.ne_zero⟩
  have hs := (Nat.squarefree_mul ((Nat.coprime_primes ip iq).mpr hne)).mpr ⟨ip.squarefree,iq.squarefree⟩
  have hn : ¬IsSquare ((p*q:ℕ):ℚ) := by
    rw [Rat.isSquare_natCast_iff]; rintro ⟨a,ha⟩
    have h1 : a=1 := by simpa using hs a (dvd_of_eq ha.symm)
    have := Nat.mul_lt_mul_of_pos_right ip.one_lt iq.pos
    rw [h1] at ha; omega
  have H := rank_bound_of_classes (p*q) hn (BSDSemiprimeDual.dual ip iq hne hp hq)
    {1,-1,((p*q:ℕ):ℤ),-((p*q:ℕ):ℤ)} (by simp) (by simp) (classes ip iq hp hq)
  simp only [Finset.card_singleton,one_mul] at H
  have K := H.trans Finset.card_le_four
  exact Nat.eq_zero_of_le_zero ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (by omega : 2^Module.finrank ℤ (congruentCurve (p*q)).Point≤2^0))
end BSDSemiprimeRank

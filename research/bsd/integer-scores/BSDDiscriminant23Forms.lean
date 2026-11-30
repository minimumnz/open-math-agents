import BSDLevel92Theta

/-! Reduction of positive binary forms of discriminant −23, and representation of split primes. -/
namespace BSDDiscriminant23Forms
open BSDBinaryTheta BSDLevel92Theta

def Represents (F : Form) (n : ℤ) : Prop := ∃ v, value F v = n

private theorem reduced (a b c x y : ℤ) (ha : 0 < a) (hl : -a ≤ b) (hr : b ≤ a)
    (hc : a ≤ c) (hd : 4*a*c-b^2=23) :
    Represents V (a*x^2+b*x*y+c*y^2) ∨ Represents U (a*x^2+b*x*y+c*y^2) := by
  have small : a ≤ 2 := by
    by_contra! h
    nlinarith [mul_nonneg (by omega : 0≤a-b) (by omega : 0≤a+b),
      mul_nonneg ha.le (sub_nonneg.mpr hc), mul_nonneg (by omega : 0≤a-3) (by omega : 0≤a+3)]
  have cases : a=1 ∨ a=2 := by omega
  rcases cases with rfl | rfl
  · left
    interval_cases b <;> norm_num at hd <;> try omega
    all_goals have eq : c=6 := by omega
    all_goals subst c
    · exact ⟨(-x,y), by dsimp [value,V]; ring⟩
    · exact ⟨(x,y), by dsimp [value,V]⟩
  · right
    interval_cases b <;> norm_num at hd <;> try omega
    all_goals have eq : c=3 := by omega
    all_goals subst c
    · exact ⟨(-x,y), by dsimp [value,U]; ring⟩
    · exact ⟨(x,y), by dsimp [value,U]⟩

theorem reduce (a b c x y : ℤ) (ha : 0<a) (hd : 4*a*c-b^2=23) :
    Represents V (a*x^2+b*x*y+c*y^2) ∨ Represents U (a*x^2+b*x*y+c*y^2) := by
  let k := (b+a)/(2*a)
  let B := b-2*a*k
  let C := a*k^2-b*k+c
  have hden : 0<2*a := by omega
  have center := Int.emod_add_mul_ediv (b+a) (2*a)
  have lo := Int.emod_nonneg (b+a) hden.ne'
  have hi := Int.emod_lt_of_pos (b+a) hden
  have l : -a ≤ B := by dsimp [B,k]; omega
  have r : B ≤ a := by dsimp [B,k]; omega
  have d : 4*a*C-B^2=23 := by dsimp [B,C]; nlinarith only [hd]
  have pos : 0<C := by
    by_contra! e
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le e,sq_nonneg B]
  have shift : a*x^2+b*x*y+c*y^2 = a*(x+k*y)^2+B*(x+k*y)*y+C*y^2 := by
    dsimp [B,C]; ring
  rw [shift]
  by_cases h : a≤C
  · exact reduced a B C _ _ ha l r h d
  · have e := reduce C B a y (x+k*y) pos (by linarith only [d] : 4*C*a-B^2=23)
    convert e using 2 <;> ring
termination_by a.toNat
decreasing_by exact (Int.toNat_lt_toNat ha).mpr (lt_of_not_ge h)

theorem split_prime (p : ℕ) [Fact p.Prime] (h2 : p≠2) (sq : IsSquare (-23:ZMod p)) :
    Represents V p ∨ Represents U p := by
  have hp := (Fact.out : p.Prime).pos
  have two : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0
    simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using
      (fun h ↦ h2 ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).mp h))
  obtain ⟨s,hs⟩ := sq
  let t := (s-1)/2
  have e : t^2+t+6=0 := by dsimp [t]; field_simp; linear_combination -hs
  let z : ℤ := t.val
  have lift : (z:ZMod p)=t := by simp [z]
  have div : (p:ℤ) ∣ z^2+z+6 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast; rwa [lift]
  obtain ⟨c,hc⟩ := div
  have d : 4*(p:ℤ)*c-(2*z+1)^2=23 := by linarith only [hc]
  simpa using reduce p (2*z+1) c 1 0 (by exact_mod_cast hp) d

end BSDDiscriminant23Forms

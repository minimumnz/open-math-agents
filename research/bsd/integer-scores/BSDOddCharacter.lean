module
public import Mathlib

public section

/-! A primary Gaussian integer whose norm reverses the quadratic twist
character. The construction applies to every odd squarefree conductor
greater than one. -/
namespace BSDOddCharacter

theorem norm_nonresidue {n : ℕ} (hs : Squarefree n) (ho : Odd n) (hn : 1<n) :
    ∃ x y : ℕ, x%4=1 ∧ y%4=0 ∧ (x^2+y^2).Coprime (4*n) ∧
      jacobiSym n (x^2+y^2) = -1 := by
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (n:=n) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,hd⟩ := hpn
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd; omega
  have hpo : Odd p := ho.of_dvd_nat ⟨d,hd⟩
  have hp2 : p ≠ 2 := ho.ne_two_of_dvd_nat ⟨d,hd⟩
  have hpd : p.Coprime d := Nat.coprime_of_squarefree_mul (hd ▸ hs)
  have h4p : p.Coprime 4 := by
    have h := (Nat.coprime_two_right.mpr hpo).pow_right 2
    simpa using h
  have hcop : p.Coprime (4*d) := h4p.mul_right hpd
  obtain ⟨t,ht⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨a,b,habt⟩ := ZMod.sq_add_sq p t
  obtain ⟨x,hxp,hxr⟩ := Nat.chineseRemainder hcop a.val 1
  obtain ⟨y,hyp,hyr⟩ := Nat.chineseRemainder hcop b.val 0
  let m := x^2+y^2
  have hr : m ≡ 1 [MOD 4*d] := by simpa [m] using (hxr.pow 2).add (hyr.pow 2)
  have h4 : m%4=1 := hr.of_dvd (dvd_mul_right 4 d)
  have hd1 : m ≡ 1 [MOD d] := hr.of_dvd (dvd_mul_left d 4)
  have hpz : (m:ZMod p)=t := by
    rw [← habt]; dsimp [m]; push_cast
    rw [(ZMod.natCast_eq_natCast_iff x a.val p).mpr hxp,(ZMod.natCast_eq_natCast_iff y b.val p).mpr hyp]
    simp
  have hneg : jacobiSym (m:ℤ) p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    simpa only [Int.cast_natCast,hpz] using ht
  have hrest : jacobiSym (m:ℤ) d=1 := by
    rw [jacobiSym.mod_left' (a₂:=1) (by exact_mod_cast hd1),jacobiSym.one_left]
  have hmn : jacobiSym m n = -1 := by
    rw [hd,jacobiSym.mul_right' _ hp.ne_zero hd0,hneg,hrest,mul_one]
  have hm : Odd m := Nat.odd_iff.mpr (by omega)
  have hN : NeZero n := ⟨hs.ne_zero⟩
  have hc : m.Coprime n := by
    have hh : (m:ℤ).gcd n=1 := by
      by_contra he
      have hz := jacobiSym.eq_zero_iff_not_coprime.mpr he
      omega
    exact_mod_cast hh
  have hcf : m.Coprime 4 := by simpa using (Nat.coprime_two_right.mpr hm).pow_right 2
  refine ⟨x,y,hxr.of_dvd (dvd_mul_right 4 d),hyr.of_dvd (dvd_mul_right 4 d),hcf.mul_right hc,?_⟩
  change jacobiSym n m = -1
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho h4]
  exact hmn

end BSDOddCharacter

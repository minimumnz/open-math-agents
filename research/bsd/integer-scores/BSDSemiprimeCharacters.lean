import BSDSemiprimeCuspSum
import BSDCharacterQuadrants
import BSDHeckeCusps

/-! The double Legendre sum of actual cusp periods is 16 modulo 32. -/
namespace BSDSemiprimeCharacters
noncomputable section
open BSDReflectedCusps BSDSemiprimeCuspSum BSDHeckeCusps

private theorem re_eq {r s : ℚ} (h : value r=value s) : reInt r=reInt s := by
  have H := congrArg Complex.re h
  simp only [re_value] at H; exact_mod_cast H

private theorem shift_neg {n : ℕ} [hn : Fact n.Prime] (x : ZMod n) (r : ℚ) :
    reInt (r+pt n (-x))=reInt (r-pt n x) := by
  apply re_eq
  have he := congr_num hn.out.ne_zero (((-x).val:ℕ):ℤ) (-(x.val:ℤ)) (by simp) r
  simpa only [Int.cast_natCast,Int.cast_neg,neg_div,sub_eq_add_neg,pt] using he

private theorem even_real (r : ℚ) : reInt (-r)=reInt r := by
  have h := congrArg Complex.re (reflected r)
  simp only [re_value,Complex.conj_re] at h; exact_mod_cast h

private theorem real_distr {p : ℕ} [hp : Fact p.Prime] (h3 : p%4=3) (r : ℚ) :
    (∑ a : ZMod p, reInt (r+pt p a))= -reInt ((p:ℚ)^2*r) := by
  have h := congrArg Complex.re (distribution h3 r)
  simp only [Complex.re_sum,Complex.neg_re,re_value] at h
  exact_mod_cast h

private theorem real_total {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hne : p≠q)
    (hp : p%4=3) (hq : q%4=3) :
    ∑ x : ZMod p, ∑ y : ZMod q, reInt (pt p x+pt q y)=1 := by
  let a : ZMod p := (q:ZMod p)^2
  have ha : a≠0 := pow_ne_zero _ (ZMod.prime_ne_zero p q hne)
  have hP (x : ZMod p) : reInt ((q:ℚ)^2*pt p x)=reInt (pt p (a*x)) := by
    have h := congr_num ip.out.ne_zero ((q:ℤ)^2*x.val) ((a*x).val:ℤ) (by simp [a]) 0
    rw [show (q:ℚ)^2*pt p x=((q:ℚ)^2*x.val)/p by unfold pt; ring]
    apply re_eq; simpa only [zero_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,pt] using h
  simp only [real_distr hq,hP,Finset.sum_neg_distrib]
  have hperm : (∑ x, reInt (pt p (a*x)))=∑ x, reInt (pt p x) :=
    Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun x ↦ reInt (pt p x))
  rw [hperm]
  have H := real_distr hp 0
  simpa using congrArg Neg.neg H

theorem signed {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hne : p≠q)
    (hp : p%8=3) (hq : q%8=3) :
    (∑ x : ZMod p, ∑ y : ZMod q, quadraticChar (ZMod p) x*quadraticChar (ZMod q) y*
      reInt (pt p x+pt q y))%32=16 := by
  let S (x : ZMod p) (y : ZMod q) := reInt (pt p x+pt q y)
  have symm (x : ZMod p) (y : ZMod q) : S (-x) (-y)=S x y := by
    unfold S
    rw [shift_neg,sub_eq_add_neg,add_comm,shift_neg,show -pt q y-pt p x= -(pt p x+pt q y) by ring,even_real]
  have z (k : ℕ) [Fact k.Prime] : pt k 0=0 := by simp [pt]
  have hr := real_distr (p:=p) (by omega) 0
  have hc := real_distr (p:=q) (by omega) 0
  have he := BSDCharacterQuadrants.correction (by omega : p%4=3) (by omega : q%4=3) S symm
    (by simp [S,z]) (by simpa [S,z] using hr) (by simpa [S,z] using hc)
    (real_total hne (by omega) (by omega))
  simp only [S,shift_neg] at he
  have H := quadrant hne hp hq
  omega
end
end BSDSemiprimeCharacters

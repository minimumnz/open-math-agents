import BSDEvenPrimeFamily

/-! A quadrant without fixed points for two primes congruent to five modulo eight.
Its raw (level-32) real periods pair under negative reciprocal residues. -/
namespace BSDFivePairQuadrant
open BSDEighthReciprocity BSDCuspEvaluator BSDJacobiPeriods

abbrev χ (p : ℕ) [Fact p.Prime] := quadraticChar (ZMod p)
def principal {p : ℕ} [Fact p.Prime] (x : ZMod p) : ℤ := if x=0 then 0 else 1
abbrev Cell {p : ℕ} [Fact p.Prime] (c : ZMod p) := {x : ZMod p // χ p (c*x) = -1}

theorem nonzero {p : ℕ} [Fact p.Prime] {c : ZMod p} (x : Cell c) : x.val≠0 := by
  intro h
  have H := x.property
  simp [h,χ] at H

theorem indicator {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c≠0) (x : ZMod p) :
    2*(if χ p (c*x) = -1 then (1:ℤ) else 0) = principal x - χ p c * χ p x := by
  by_cases hx : x=0
  · subst x; simp [principal,χ]
  have H := quadraticChar_dichotomy (mul_ne_zero hc hx)
  rw [← map_mul]
  rcases H with h|h <;> simp [χ,h,principal,hx]

theorem card {p : ℕ} [Fact p.Prime] (hp : p%4=1) {c : ZMod p} (hc : c≠0) :
    2*(Fintype.card (Cell c):ℤ)=(p:ℤ)-1 := by
  classical
  have H := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ ↦ indicator hc x)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,
    show ∑ x : ZMod p, χ p x=0 from quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega),
    mul_zero,sub_zero] at H
  have count : (∑ x : ZMod p, if χ p (c*x)= -1 then (1:ℤ) else 0)= Fintype.card (Cell c) := by
    simp [Fintype.card_subtype,Finset.sum_boole]
  have pp : (∑ x : ZMod p, principal x)=(p:ℤ)-1 := by
    have he (x : ZMod p) : principal x=1-(if x=0 then 1 else 0) := by
      by_cases h : x=0 <;> simp [principal,h]
    simp [he,Finset.sum_sub_distrib]
  rwa [count,pp] at H

private theorem chi_minus {p : ℕ} [Fact p.Prime] (h : p%4=1) : χ p (-1)=1 := by
  simpa [χ,legendreSym] using (legendreSym.at_neg_one (p:=p) (by omega)).trans
    (ZMod.χ₄_nat_one_mod_four (by omega))

private theorem chi_eight {p : ℕ} [Fact p.Prime] (h : p%8=5) : χ p 8= -1 := by
  have ht := legendreSym.at_two (p:=p) (by omega)
  rw [ZMod.χ₈_nat_mod_eight,h] at ht
  have hh : χ p 2= -1 := by simpa [χ,legendreSym] using ht
  rw [show (8:ZMod p)=2^3 by norm_num,map_pow,hh]; norm_num

private theorem char_root {p : ℕ} [Fact p.Prime] (h : p%8=5) {u : ZMod p}
    (hu : (8*u)^2= -1) : χ p u≠ -1 := by
  intro hn
  have hE := chi_eight h
  have h8 : (8 : ZMod p)≠0 := by intro z; simp [z,χ] at hE
  have h0 : u≠0 := by intro z; simp [z,χ] at hn
  have h1 : χ p (8*u)=1 := by rw [map_mul,hE,hn]; rfl
  have sq := (quadraticChar_one_iff_isSquare (mul_ne_zero h8 h0)).mp h1
  have he := (ZMod.euler_criterion p (mul_ne_zero h8 h0)).mp sq
  have hd : p/2=2*(2*(p/8)+1) := by omega
  rw [hd,pow_mul,hu,show (-1:ZMod p)^(2*(p/8)+1)= -1 by simp [pow_add,pow_mul]] at he
  have two : (2:ZMod p)≠0 := by
    exact_mod_cast (show ((2:ℕ):ZMod p)≠0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  exact two (by linear_combination -he)

private def partnerVal {p : ℕ} [Fact p.Prime] (c x : ZMod p) := -(64*c^2*x)⁻¹

private theorem eight_ne {p : ℕ} [Fact p.Prime] (hp : p%4=1) : (8:ZMod p)≠0 := by
  have h2 : (2:ZMod p)≠0 := by
    exact_mod_cast (show ((2:ℕ):ZMod p)≠0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by
        have h := (Fact.out : p.Prime).two_le; omega))
  rw [show (8:ZMod p)=2^3 by norm_num]; exact pow_ne_zero _ h2

private theorem partner_rel {p : ℕ} [Fact p.Prime] (hp : p%4=1) {c x : ZMod p}
    (hc : c≠0) (hx : x≠0) : 64*(c*x)*(c*partnerVal c x)= -1 := by
  have h8 := eight_ne hp
  have h64 : (64:ZMod p)≠0 := by rw [show (64:ZMod p)=8^2 by norm_num]; exact pow_ne_zero _ h8
  unfold partnerVal; field_simp

def partner {p : ℕ} [Fact p.Prime] (hp : p%4=1) {c : ZMod p} (hc : c≠0) (x : Cell c) : Cell c :=
  ⟨partnerVal c x,by
    have he := congrArg (χ p) (partner_rel hp hc (nonzero x))
    have h64 : χ p 64=1 := by rw [show (64:ZMod p)=8^2 by norm_num,map_pow]; exact quadraticChar_sq_one (eight_ne hp)
    rw [map_mul,map_mul (χ p) 64,h64,one_mul,x.property,chi_minus hp] at he
    omega⟩

theorem partner_invol {p : ℕ} [Fact p.Prime] (hp : p%4=1) {c : ZMod p} (hc : c≠0) :
    Function.Involutive (partner hp hc) := by
  intro x
  have h₁ := partner_rel hp hc (nonzero x)
  have h₂ := partner_rel hp hc (nonzero (partner hp hc x))
  apply Subtype.ext
  have hh : (64*(c*(partner hp hc x).val)*c)*((partner hp hc (partner hp hc x)).val-x.val)=0 := by
    change (64*(c*partnerVal c x.val)*c)*(partnerVal c (partner hp hc x).val-x.val)=0
    change 64*(c*partnerVal c x.val)*(c*partnerVal c (partner hp hc x).val)= -1 at h₂
    linear_combination h₂-h₁
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp hh).resolve_left
  intro z
  have he : 64*(c*x.val)*(c*partnerVal c x.val)=0 := by
    change 64*(c*partnerVal c x.val)*c=0 at z
    linear_combination x.val*z
  rw [he] at h₁; exact zero_ne_one (by linear_combination -h₁)

theorem partner_free {p : ℕ} [Fact p.Prime] (hp : p%8=5) {c : ZMod p} (hc : c≠0) (x : Cell c) :
    partner (p:=p) (by omega) hc x≠x := by
  intro he
  have hh := congrArg Subtype.val he
  change partnerVal c x.val=x.val at hh
  have H := partner_rel (p:=p) (by omega) hc (nonzero x)
  rw [hh] at H
  exact char_root hp (u:=c*x.val) (by linear_combination H) x.property

def pt {p : ℕ} (x : ZMod p) : ℚ := (x.val:ℚ)/p
def rawAt (r : ℚ) : ℤ := (evaluate r).re
def pair {p q : ℕ} (x : ZMod p) (y : ZMod q) := rawAt (1/8+pt x+pt y)

private theorem cusp_recip {n a b : ℤ} (ho : Odd n) (h : n∣64*a*b+1) :
    evaluate (cusp n a)=evaluate (cusp n b) := by
  have he := inverse (a:=a) (b:=-b) ho (by obtain ⟨k,hk⟩ := h; exact ⟨-k,by linear_combination -hk⟩)
  have hq : -cusp n (-b)+1/4=cusp n b := by unfold cusp; push_cast; ring
  rw [evaluate_neg,← evaluate_quarter,hq] at he
  exact he

private def num {p q : ℕ} (x : ZMod p) (y : ZMod q) : ℤ := (x.val:ℤ)*q+(y.val:ℤ)*p
private theorem fraction {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (x : ZMod p) (y : ZMod q) :
    cusp ((p:ℤ)*q) (num x y) = 1/8+pt x+pt y := by
  unfold cusp num pt; push_cast
  field_simp [show (p:ℚ)≠0 by exact_mod_cast ip.out.ne_zero,show (q:ℚ)≠0 by exact_mod_cast iq.out.ne_zero]; ring

private theorem cell_data {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime]
    (hp : p%8=5) (hq : q%4=1) (hne : p≠q) (x : Cell (q:ZMod p)) (y : Cell (p:ZMod q)) :
    let Q := ZMod.prime_ne_zero p q hne
    let P := ZMod.prime_ne_zero q p hne.symm
    pair ((partner (p:=p) (by omega) Q x).val) ((partner hq P y).val) = pair x.val y.val ∧ pair x.val y.val%4=(if q%8=5 then 1 else 3) := by
  let Q := ZMod.prime_ne_zero p q hne
  let P := ZMod.prime_ne_zero q p hne.symm
  let x' := partner (p:=p) (by omega) Q x
  let y' := partner hq P y
  let A := num x.val y.val
  let B := num x'.val y'.val
  have hAp : (A:ZMod p)=(q:ZMod p)*x.val := by simp [A,num,mul_comm]
  have hAq : (A:ZMod q)=(p:ZMod q)*y.val := by simp [A,num,mul_comm]
  have hBp : (B:ZMod p)=(q:ZMod p)*x'.val := by simp [B,num,mul_comm]
  have hBq : (B:ZMod q)=(p:ZMod q)*y'.val := by simp [B,num,mul_comm]
  have hd : ((p:ℤ)*q)∣64*A*B+1 := by
    apply ((Nat.coprime_primes ip.out iq.out).mpr hne).isCoprime.mul_dvd
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; push_cast; rw [hAp,hBp]
      exact add_eq_zero_iff_eq_neg.mpr (partner_rel (p:=p) (by omega) Q (nonzero x))
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; push_cast; rw [hAq,hBq]
      exact add_eq_zero_iff_eq_neg.mpr (partner_rel hq P (nonzero y))
  have ho : Odd ((p:ℤ)*q) := (Int.odd_iff.mpr (by omega):Odd (p:ℤ)).mul (Int.odd_iff.mpr (by omega))
  have HC := cusp_recip ho hd
  have hco : IsCoprime A ((p:ℤ)*q) := by
    obtain ⟨k,hk⟩ := hd
    exact ⟨-64*B,k,by linear_combination -hk⟩
  have hc : (evaluate (cusp ((p:ℤ)*q) A)).re%4=(if q%8=5 then 1 else 3) := by
    split <;> rename_i he
    · apply real_mod_four _ hco
      rw [Int.mul_emod,show (p:ℤ)%8=5 by omega,show (q:ℤ)%8=5 by omega]; decide
    · apply real_mod_four_five _ hco
      rw [Int.mul_emod,show (p:ℤ)%8=5 by omega,show (q:ℤ)%8=1 by omega]; decide
  change (evaluate (1/8+pt x'.val+pt y'.val)).re = _ ∧ (evaluate (1/8+pt x.val+pt y.val)).re%4=_
  dsimp only [A,B] at hc HC
  rw [fraction,fraction] at HC
  rw [fraction] at hc
  exact ⟨congrArg Zsqrtd.re HC.symm,hc⟩

private theorem paired {α : Type*} [Fintype α] (τ : α → α) (iv : Function.Involutive τ)
    (hf : ∀ x, τ x ≠ x) (f : α → ℤ) (inv : ∀ x, f (τ x)=f x) (k : ℤ) (hm : ∀ x, f x%4=k) :
    (∑ x, f x)%8=((Fintype.card α:ℤ)*k)%8 := by
  classical
  let g (x : α) := (f x-k)/4
  have H : (∑ x, (g x:ZMod 2))=0 := by
    apply Finset.sum_ninvolution τ
    · intro x; rw [show g (τ x)=g x by simp [g,inv]]
      exact CharTwo.add_self_eq_zero _
    · intro x _; exact hf x
    · simp
    · intro x; exact iv x
  have hd : (2:ℤ) ∣ ∑ x, g x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact H)
  obtain ⟨v,hv⟩ := hd
  have hh (x : α) : f x=k+4*g x := by dsimp [g]; have := hm x; omega
  have ht : (∑ x, f x)=(Fintype.card α:ℤ)*k+4*∑ x, g x := by
    calc
      _ = ∑ x, (k+4*g x) := Finset.sum_congr rfl fun x _ ↦ hh x
      _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum]
  omega

private theorem quadrant_card {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hne : p≠q)
    (hp : p%8=5) (hq : q%4=1) :
    (∑ x : Cell (q:ZMod p), ∑ y : Cell (p:ZMod q), pair x.val y.val)%8 =
    ((Fintype.card (Cell (q:ZMod p)):ℤ)*Fintype.card (Cell (p:ZMod q))*(if q%8=5 then 1 else 3))%8 := by
  let Q := ZMod.prime_ne_zero p q hne
  let P := ZMod.prime_ne_zero q p hne.symm
  have hp4 : p%4=1 := by omega
  let τ (z : Cell (q:ZMod p) × Cell (p:ZMod q)) := (partner hp4 Q z.1,partner hq P z.2)
  let f (z : Cell (q:ZMod p) × Cell (p:ZMod q)) := pair z.1.val z.2.val
  have H := paired τ (fun z ↦ Prod.ext (partner_invol hp4 Q _) (partner_invol hq P _))
    (fun z h ↦ partner_free hp Q z.1 (congrArg Prod.fst h)) f
    (fun z ↦ (cell_data hp hq hne z.1 z.2).1) _ (fun z ↦ (cell_data hp hq hne z.1 z.2).2)
  simpa only [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,f] using H

theorem quadrant {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hne : p≠q)
    (hp : p%8=5) (hq : q%8=5) :
    (∑ x : Cell (q:ZMod p), ∑ y : Cell (p:ZMod q), pair x.val y.val)%8=4 := by
  have H := quadrant_card hne hp (show q%4=1 by omega)
  rw [if_pos hq,mul_one] at H
  have hpC := card (show p%4=1 by omega) (ZMod.prime_ne_zero p q hne)
  have hqC := card (show q%4=1 by omega) (ZMod.prime_ne_zero q p hne.symm)
  let a : ℤ := Fintype.card (Cell (q:ZMod p))
  let b : ℤ := Fintype.card (Cell (p:ZMod q))
  have ha : a=4*(a/4)+2 := by dsimp only [a]; omega
  have hb : b=4*(b/4)+2 := by dsimp only [b]; omega
  have hprod : a*b=8*(2*(a/4)*(b/4)+a/4+b/4)+4 := by
    generalize a/4=u at ha ⊢; generalize b/4=v at hb ⊢; rw [ha,hb]; ring
  change _%8=(a*b)%8 at H
  omega

theorem mixed_quadrant {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hne : p≠q)
    (hp : p%8=5) (hq : q%8=1) :
    (∑ x : Cell (q:ZMod p), ∑ y : Cell (p:ZMod q), pair x.val y.val)%8=0 := by
  have H := quadrant_card hne hp (show q%4=1 by omega)
  rw [if_neg (show q%8≠5 by omega)] at H
  have hpC := card (show p%4=1 by omega) (ZMod.prime_ne_zero p q hne)
  have hqC := card (show q%4=1 by omega) (ZMod.prime_ne_zero q p hne.symm)
  let a : ℤ := Fintype.card (Cell (q:ZMod p))
  let b : ℤ := Fintype.card (Cell (p:ZMod q))
  have ha : a=2*(a/2) := by dsimp only [a]; omega
  have hb : b=4*(b/4) := by dsimp only [b]; omega
  have hab : a*b*3=8*(3*(a/2)*(b/4)) := by
    generalize a/2=u at ha ⊢; generalize b/4=v at hb ⊢; rw [ha,hb]; ring
  change _%8=(a*b*3)%8 at H
  rw [hab] at H; omega

end BSDFivePairQuadrant

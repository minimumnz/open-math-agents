import BSDMixedPairFamily

/-! Untranslated imaginary cusp periods for odd parameters congruent to three modulo eight. -/
namespace BSDOddPairQuadrant
open BSDPeriodMatrices BSDCuspAction BSDPeriodResidues BSDReflectedCusps BSDCuspEvaluator
open BSDFivePairQuadrant BSDJacobiPeriods

def imAt (r : ℚ) : ℤ := (evaluate r).im
def imPair {p q : ℕ} (x : ZMod p) (y : ZMod q) := imAt (pt x+pt y)

theorem im_correct (r : ℚ) : (imAt r:ℝ)=(value r).im := by
  rw [← correct,← GaussianInt.intCast_im]; rfl

theorem im_recip {a b k n : ℤ} (hn : 0<n) (h : k*n-32*a*b=1) (h8 : n%8=3) :
    imAt ((a:ℚ)/n)=imAt ((b:ℚ)/n) ∧ imAt ((a:ℚ)/n)%4=2 := by
  let m : Mat := ⟨k,4*a,4*b,n⟩
  obtain ⟨w,hw⟩ := exists_word m (by dsimp [m,det]; linear_combination h)
  have hA := at_origin w
  rw [hw] at hA
  have hv := at_unique (at_value a n hn.ne') hA
  have hb : (matrix w).b%4=0 := by rw [hw]; dsimp [m]; omega
  have hc : (matrix w).c%4=0 := by rw [hw]; dsimp [m]; omega
  rw [affine_action,regular_phase w hb hc,phase_zero] at hv
  have z := congrArg Complex.im hv
  rw [← im_correct] at z
  simp [shift] at z
  refine ⟨?_,?_⟩
  · apply Int.cast_injective (α:=ℝ)
    rw [im_correct,im_correct,(same_inverse hn h).1]
  · rw [show imAt ((a:ℚ)/n)=(affine w).i by exact_mod_cast z]
    exact ordinary_imag w hb hc (by rw [hw]; exact h8)

theorem im_mod_four {a n : ℤ} (hn : 0<n) (h8 : n%8=3) (hcop : IsCoprime a n) :
    imAt ((a:ℚ)/n)%4=2 := by
  have ho : Odd n := Int.odd_iff.mpr (by omega)
  have hc : IsCoprime (32*a) n :=
    (show IsCoprime 32 n by simpa using (Int.isCoprime_two_left.mpr ho).pow_left (m:=5)).mul_left hcop
  obtain ⟨b,k,hk⟩ := hc
  exact (im_recip (b:=-b) (k:=k) hn (by linear_combination hk) h8).2

private theorem root {p : ℕ} [Fact p.Prime] (hp : p%8=1 ∨ p%8=3) {c : ZMod p} (hc : c≠0) :
    ∃ r : ZMod p, r≠0 ∧ 32*c^2*r^2= -1 := by
  obtain ⟨w,hw⟩ := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mpr hp
  have h2 : (2:ZMod p)≠0 := by
    exact_mod_cast (show ((2:ℕ):ZMod p)≠0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by
        have := (Fact.out : p.Prime).two_le; omega))
  have h8 : (8:ZMod p)≠0 := by rw [show (8:ZMod p)=2^3 by norm_num]; exact pow_ne_zero _ h2
  let r := w/(8*c)
  have he : 32*c^2*r^2= -1 := by dsimp [r]; field_simp; linear_combination -32*hw
  exact ⟨r,fun h ↦ by simp [h] at he,he⟩

private def recip {p : ℕ} [Fact p.Prime] {c r : ZMod p} (hr : r≠0) (x : Cell c) : Cell c :=
  ⟨r^2/x.val,by
    have hx := nonzero x
    have h : χ p (c*(r^2/x.val)) * χ p x = χ p c := by
      rw [← map_mul,show c*(r^2/x.val)*x.val=c*r^2 by field_simp,map_mul,map_pow,quadraticChar_sq_one hr,mul_one]
    have hh := x.property
    rw [map_mul] at hh
    rcases quadraticChar_dichotomy hx with hhx|hhx <;> change χ p x.val=_ at hhx <;>
      rw [hhx] at h hh <;> omega⟩

private theorem iv {p : ℕ} [Fact p.Prime] {c r : ZMod p} (hr : r≠0) (x : Cell c) :
    recip hr (recip hr x)=x := by
  apply Subtype.ext; change r^2/(r^2/x.val)=x.val
  field_simp [hr,nonzero x]

private theorem free {p : ℕ} [Fact p.Prime] (hp : p%4=1) {r : ZMod p} (hr : r≠0) (x : Cell r) :
    recip hr x≠x := by
  intro he
  have h := (div_eq_iff (nonzero x)).mp (congrArg Subtype.val he : r^2/x.val=x.val)
  rw [← sq] at h
  have hh := x.property
  have hχ : (χ p r)^2=1 := quadraticChar_sq_one hr
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · rw [← h,← sq,map_pow] at hh; exact absurd (hχ.symm.trans hh) (by decide)
  · have hx : x.val= -r := by simpa using (congrArg Neg.neg h).symm
    rw [hx,mul_neg,neg_eq_neg_one_mul,map_mul,chi_minus hp,one_mul,← sq,map_pow] at hh
    exact absurd (hχ.symm.trans hh) (by decide)

private theorem rel {p : ℕ} [Fact p.Prime] {r c d : ZMod p} (hr : r≠0) (he : 32*d^2*r^2= -1)
    (x : Cell c) : 32*(d*x.val)*(d*(recip hr x).val)= -1 := by
  change 32*(d*x.val)*(d*(r^2/x.val))= -1
  field_simp [nonzero x]; linear_combination he

private def num {p q : ℕ} (x : ZMod p) (y : ZMod q) : ℤ := (x.val:ℤ)*q+(y.val:ℤ)*p
private theorem fraction {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (x : ZMod p) (y : ZMod q) :
    ((num x y:ℤ):ℚ)/((p:ℤ)*q:ℤ)=pt x+pt y := by
  unfold num pt; push_cast
  field_simp [show (p:ℚ)≠0 by exact_mod_cast ip.out.ne_zero,show (q:ℚ)≠0 by exact_mod_cast iq.out.ne_zero]

private theorem cell_data {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime]
    (hp : p%8=1) (hq : q%8=3) {r : ZMod p} {t : ZMod q}
    (hr : r≠0) (ht : t≠0) (hR : 32*(q:ZMod p)^2*r^2= -1) (hT : 32*(p:ZMod q)^2*t^2= -1)
    (x : Cell r) (y : Cell (1:ZMod q)) :
    imPair (recip hr x).val (recip ht y).val=imPair x.val y.val ∧ imPair x.val y.val%4=2 := by
  let x' := recip hr x
  let y' := recip ht y
  let A := num x.val y.val
  let B := num x'.val y'.val
  have hAp : (A:ZMod p)=(q:ZMod p)*x.val := by simp [A,num,mul_comm]
  have hAq : (A:ZMod q)=(p:ZMod q)*y.val := by simp [A,num,mul_comm]
  have hBp : (B:ZMod p)=(q:ZMod p)*x'.val := by simp [B,num,mul_comm]
  have hBq : (B:ZMod q)=(p:ZMod q)*y'.val := by simp [B,num,mul_comm]
  have hd : ((p:ℤ)*q)∣32*A*B+1 := by
    apply ((Nat.coprime_primes ip.out iq.out).mpr (by omega)).isCoprime.mul_dvd
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; push_cast; rw [hAp,hBp]
      exact add_eq_zero_iff_eq_neg.mpr (rel hr hR x)
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; push_cast; rw [hAq,hBq]
      exact add_eq_zero_iff_eq_neg.mpr (rel ht hT y)
  obtain ⟨k,hk⟩ := hd
  have H := im_recip (a:=A) (b:=B) (k:=k) (n:=(p:ℤ)*q) (mul_pos (by omega) (by omega)) (by linear_combination -hk)
    (by rw [Int.mul_emod,show (p:ℤ)%8=1 by omega,show (q:ℤ)%8=3 by omega]; decide)
  dsimp only [A,B] at H
  rw [fraction,fraction] at H
  exact ⟨H.1.symm,H.2⟩

theorem free_quadrant {p q : ℕ} [ip : Fact p.Prime] [iq : Fact q.Prime] (hp : p%8=1) (hq : q%8=3) :
    ∃ r : ZMod p, r≠0 ∧ (∑ x : Cell r, ∑ y : Cell (1:ZMod q), imPair x.val y.val)%8=0 := by
  obtain ⟨r,hr,hR⟩ := root (Or.inl hp) (ZMod.prime_ne_zero p q (by omega))
  obtain ⟨t,ht,hT⟩ := root (Or.inr hq) (ZMod.prime_ne_zero q p (by omega))
  let τ (z : Cell r × Cell (1:ZMod q)) := (recip hr z.1,recip ht z.2)
  let f (z : Cell r × Cell (1:ZMod q)) := imPair z.1.val z.2.val
  have H := paired τ (fun z ↦ Prod.ext (iv hr _) (iv ht _))
    (fun z h ↦ free (by omega) hr z.1 (congrArg Prod.fst h)) f
    (fun z ↦ (cell_data hp hq hr ht hR hT z.1 z.2).1) 2 (fun z ↦ (cell_data hp hq hr ht hR hT z.1 z.2).2)
  simp only [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,f] at H
  have hc := card (show p%4=1 by omega) hr
  obtain ⟨k,hk⟩ : (4:ℤ)∣(Fintype.card (Cell r):ℤ) := by omega
  refine ⟨r,hr,?_⟩
  simpa only [hk,show ∀ u : ℤ, 4*k*u*2=8*(k*u) by intro u; ring,Int.mul_emod_right] using H

end BSDOddPairQuadrant

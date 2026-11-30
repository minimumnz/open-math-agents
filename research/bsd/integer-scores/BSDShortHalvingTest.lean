import BSDShortTwoDivision
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! A finite rational two-division test. Clearing the quartic denominator
gives a monic polynomial over ℤ, so only signed divisors can be roots. -/
namespace BSDShortHalvingTest
open Polynomial BSDRankZeroIsogenyClass BSDShortTwoDivision

def scale (a x y : ℚ) := Nat.lcm (Nat.lcm a.den x.den) y.den
def multiple (x : ℚ) (N : ℕ) : ℤ := x.num*((N/x.den : ℕ):ℤ)

private theorem cast_multiple (x : ℚ) {N : ℕ} (h : x.den∣N) : (multiple x N:ℚ)=x*N := by
  simp only [multiple,Int.cast_mul,Int.cast_natCast]
  rw [←Rat.mul_den_eq_num, mul_assoc,←Nat.cast_mul,Nat.mul_div_cancel' h]

def coeffX (a x y : ℚ) : ℤ := multiple x (scale a x y)*scale a x y
def coeffY (a x y : ℚ) : ℤ := multiple y (scale a x y)*(scale a x y)^2
def coeffA (a x y : ℚ) : ℤ := multiple a (scale a x y)*(scale a x y)^3

def constant (A X : ℤ) := -3*X^2-4*A
def evaluate {S : Type*} [CommRing S] (A X Y T : S) := T^4-6*X*T^2+8*Y*T-3*X^2-4*A

theorem integral_roots (a x y : ℚ) :
    (∃ t : ℚ, quartic a x y t=0) ↔ ∃ T : ℤ, evaluate (coeffA a x y) (coeffX a x y) (coeffY a x y) T=0 := by
  let N := scale a x y
  let A := coeffA a x y
  let X' := coeffX a x y
  let Y := coeffY a x y
  have hn : N≠0 := Nat.lcm_ne_zero (Nat.lcm_ne_zero a.den_ne_zero x.den_ne_zero) y.den_ne_zero
  have hq : (N:ℚ)≠0 := by exact_mod_cast hn
  have dx : x.den∣N := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  have dy : y.den∣N := Nat.dvd_lcm_right _ _
  have da : a.den∣N := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  have hx : (X':ℚ)=x*N^2 := by
    change ((multiple x N*(N:ℤ):ℤ):ℚ)=_; rw [Int.cast_mul,cast_multiple x dx]
    change x*(N:ℚ)*N=_; ring
  have hy : (Y:ℚ)=y*N^3 := by
    change ((multiple y N*(N:ℤ)^2:ℤ):ℚ)=_; rw [Int.cast_mul,cast_multiple y dy]
    push_cast; change y*(N:ℚ)*N^2=_; ring
  have ha : (A:ℚ)=a*N^4 := by
    change ((multiple a N*(N:ℤ)^3:ℤ):ℚ)=_; rw [Int.cast_mul,cast_multiple a da]
    push_cast; change a*(N:ℚ)*N^3=_; ring
  have equiv (t : ℚ) : evaluate (A:ℚ) (X':ℚ) (Y:ℚ) (N*t)=(N:ℚ)^4*quartic a x y t := by
    rw [hx,hy,ha]; unfold evaluate quartic; ring
  constructor
  · rintro ⟨t,ht⟩
    let P : ℤ[X] := X^4+(C (-6*X')*X^2+C (8*Y)*X+C (constant A X'))
    have hm : P.Monic := by apply monic_X_pow_add; compute_degree; norm_num
    have he : aeval ((N:ℚ)*t) P=0 := by
      have H := equiv t; rw [ht,mul_zero] at H
      simp only [P,map_add,map_mul,map_pow,aeval_X,aeval_C,show ∀ z : ℤ, algebraMap ℤ ℚ z=(z:ℚ) from fun _ ↦ rfl]
      unfold evaluate at H; unfold constant; push_cast; linear_combination H
    obtain ⟨T,hT,_⟩ := exists_integer_of_is_root_of_monic hm he
    refine ⟨T,?_⟩
    apply Int.cast_injective (α:=ℚ)
    push_cast [evaluate]
    have H := equiv t; rw [ht,mul_zero,hT] at H
    exact H
  · rintro ⟨T,hT⟩
    refine ⟨T/N,?_⟩
    have H := equiv ((T:ℚ)/N)
    rw [show (N:ℚ)*(T/N)=(T:ℚ) by field_simp] at H
    exact (mul_eq_zero.mp (H.symm.trans (by unfold evaluate at *; exact_mod_cast hT))).resolve_left (pow_ne_zero _ hq)

def test (a x y : ℚ) : Bool :=
  let A := coeffA a x y
  let X := coeffX a x y
  let Y := coeffY a x y
  let c := constant A X
  decide (c=0 ∨ ∃ t∈c.divisors, evaluate A X Y t=0)

theorem test_iff {a b x y : ℚ} [(short a b).IsElliptic] (h : (short a b).Nonsingular x y) :
    test a x y=true ↔ ∃ Q : (short a b).Point, 2 • Q=.some x y h := by
  rw [half_iff h,integral_roots,test]
  let A := coeffA a x y
  let X := coeffX a x y
  let Y := coeffY a x y
  change decide (constant A X=0 ∨ ∃ t∈(constant A X).divisors, evaluate A X Y t=0)=true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro (hc|⟨t,_,ht⟩)
    · exact ⟨0,by simpa [evaluate,constant] using hc⟩
    · exact ⟨t,ht⟩
  · rintro ⟨t,ht⟩
    by_cases h0 : constant A X=0
    · exact Or.inl h0
    refine Or.inr ⟨t,Int.mem_divisors.mpr ⟨⟨-(t^3-6*X*t+8*Y),?_⟩,h0⟩,ht⟩
    change evaluate A X Y t=0 at ht
    unfold evaluate at ht; unfold constant; linear_combination ht

theorem obstruct {a b x y : ℚ} [(short a b).IsElliptic] (h : (short a b).Nonsingular x y) (q : ℕ)
    (bad : ∀ T : ZMod q, evaluate (coeffA a x y:ZMod q) (coeffX a x y:ZMod q) (coeffY a x y:ZMod q) T≠0) :
    ¬∃ Q : (short a b).Point, 2 • Q=.some x y h := by
  rw [half_iff h,integral_roots]
  rintro ⟨T,hT⟩
  exact bad T (by simpa [evaluate] using congrArg (Int.castRingHom (ZMod q)) hT)

end BSDShortHalvingTest

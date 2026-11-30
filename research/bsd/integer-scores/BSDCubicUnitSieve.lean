import BSDUnitCosetRank
import BSDCubicUnitResidues
import BSDShortSmallDiscriminant

/-! A rank sieve for general short cubics based on a unit of norm one and
congruences modulo eight. -/
namespace BSDCubicUnitSieve
open BSDShortCubicField BSDShortCubicIntegers BSDShortCubicIndex BSDShortDescentBound
open BSDRankZeroIsogenyClass BSDIdealSquareSupport BSDCubicUnitResidues
open WeierstrassCurve
noncomputable section
variable (A B : ℤ) [Fact (Irreducible (f A B))]

private theorem norm_shift (k : ℤ) : Algebra.norm ℤ ((k:R A B)+root A B)=k^3+A*k-B := by
  simpa [sub_eq_add_neg] using BSDShortCubicIntegers.norm A B k (-1)

private def shiftUnit (k : ℤ) (h : k^3+A*k-B=1) : (R A B)ˣ := by
  let t := root A B
  have e : t^3+A*t+B=0 := by
    apply Subtype.ext
    change (θ A B)^3+(A:F A B)*θ A B+B=0
    simpa using root_eq (A:ℚ) (B:ℚ)
  have v : ((k:R A B)+t)*(t^2-k*t+(k^2+A))=1 := by
    have hh := congrArg (Int.castRingHom (R A B)) h
    simp only [Int.coe_castRingHom,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_one] at hh
    linear_combination e+hh
  exact ⟨k+t,t^2-k*t+(k^2+A),v,by rw [mul_comm]; exact v⟩

variable [(short A B).IsElliptic]

theorem bound (k : ℤ) (h : k^3+A*k-B=1) (odd : Odd (indexDet A B)) (block : Blocks A B k) :
    2*2^Module.finrank ℤ (short A B).Point ≤ 2^(exceptional A B).card*
      (Nat.card (TwoClasses (R A B))*2^NumberField.Units.rank (F A B)) := by
  apply BSDUnitCosetRank.bound A B (shiftUnit A B k h)
  · change 0<Algebra.norm ℚ (((k:R A B)+root A B:R A B):F A B)
    rw [←Algebra.coe_norm_int,norm_shift,h]; norm_num
  · intro P w
    cases P with
    | zero =>
      have ex := exclude A B k odd block 1 0 (by decide) w
      simpa only [numerator,shiftUnit,Int.cast_one,Nat.cast_zero,zero_pow (by decide : 2≠0),zero_mul,sub_zero] using ex
    | some x y p =>
      obtain ⟨n,_,den,_,cop,_⟩ := BSDShortIntegralPoints.primitive (BSDShortTwoDivision.equation.mp p.1)
      simpa only [numerator,den,Nat.cast_pow,shiftUnit] using exclude A B k odd block x.num n cop w

omit [(short A B).IsElliptic] in
private theorem odd_index (sf : Squarefree (delta A B)) : Odd (indexDet A B) := by
  have unit : IsUnit (indexDet A B) := sf _ ⟨NumberField.discr (F A B),by rw [discr_index,pow_two]⟩
  rcases Int.isUnit_iff.mp unit with u|u <;> rw [u] <;> decide

theorem class_bound (k : ℤ) (h : k^3+A*k-B=1) (block : Blocks A B k)
    (sf : Squarefree (delta A B)) (neg : delta A B<0) :
    2^Module.finrank ℤ (short A B).Point ≤ Nat.card (TwoClasses (R A B)) := by
  have H := bound A B k h (odd_index A B sf) block
  rw [exceptional_eq_empty A B sf,BSDShortSmallDiscriminant.unit_rank_of_neg A B neg] at H
  simp only [Finset.card_empty,pow_zero,one_mul,pow_one] at H
  omega

theorem rank_zero_of_odd_class_number (k : ℤ) (h : k^3+A*k-B=1) (block : Blocks A B k)
    (sf : Squarefree (delta A B)) (neg : delta A B<0) (odd : Odd (NumberField.classNumber (F A B))) :
    Module.finrank ℤ (short A B).Point=0 := by
  have card : (Nat.card (ClassGroup (R A B))).Coprime 2 := by
    rw [Nat.card_eq_fintype_card]; exact odd.coprime_two_right
  have one (v : TwoClasses (R A B)) : v.val=1 := by
    apply card.pow_left_bijective.1
    exact v.prop.trans (one_pow 2).symm
  let : Subsingleton (TwoClasses (R A B)) := ⟨fun a b ↦ Subtype.ext ((one a).trans (one b).symm)⟩
  have H := class_bound A B k h block sf neg
  rw [Nat.card_unique] at H
  by_contra hn
  have lo := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤Module.finrank ℤ (short A B).Point by omega)
  omega

theorem rank_zero (k : ℤ) (h : k^3+A*k-B=1) (block : Blocks A B k)
    (sf : Squarefree (delta A B)) (small : -49≤delta A B) (neg : delta A B<0) :
    Module.finrank ℤ (short A B).Point=0 := by
  have hi := bound A B k h (odd_index A B sf) block
  rw [exceptional_eq_empty A B sf] at hi
  simp only [Finset.card_empty,pow_zero,one_mul] at hi
  have hf := BSDShortSmallDiscriminant.field_bound A B sf small neg
  by_contra hn
  have lo := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤Module.finrank ℤ (short A B).Point by omega)
  omega

end
end BSDCubicUnitSieve

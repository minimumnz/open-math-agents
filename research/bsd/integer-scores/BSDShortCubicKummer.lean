import BSDRankZeroIsogenyClass

/-! The abscissa map from a short Weierstrass curve to the square classes
of a field containing a nonrational root of its cubic. -/
namespace BSDShortCubicKummer
open WeierstrassCurve WeierstrassCurve.Affine BSDRankZeroIsogenyClass Polynomial
noncomputable section

variable (F : Type*) [Field F]

def squares : Subgroup Fˣ := (powMonoidHom (α:=Fˣ) 2).range
abbrev Classes := Fˣ ⧸ squares F
instance : CommGroup (Classes F) := QuotientGroup.Quotient.commGroup (squares F)
def proj := QuotientGroup.mk' (squares F)

theorem trivial_iff (v : Fˣ) : proj F v=1 ↔ ∃ r : F, r^2=(v:F) := by
  change (QuotientGroup.mk v : Classes F)=1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨w,h⟩; exact ⟨w,congrArg Units.val h⟩
  · rintro ⟨w,h⟩
    have hne : w≠0 := by rintro rfl; apply v.ne_zero; simpa using h.symm
    exact ⟨Units.mk0 w hne,Units.ext h⟩

theorem exponent (g : Classes F) : g^2=1 := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (squares F) g
  change (proj F u)^2=1
  rw [←map_pow,trivial_iff]; exact ⟨u,rfl⟩

variable {F} [CharZero F] {a b : ℚ} {θ : F}
variable (hθ : ∀ x : ℚ, (x:F)-θ≠0)
variable (hr : θ^3+(a:F)*θ+b=0)

def value (x : ℚ) : Classes F := proj F (Units.mk0 ((x:F)-θ) (hθ x))
def pointClass (P : (short a b).Point) : Classes F := match P with
  | .zero => 1
  | .some x _ _ => value hθ x

omit [CharZero F] in
theorem value_iff (x : ℚ) : value hθ x=1 ↔ ∃ w : F, w^2=(x:F)-θ := trivial_iff _ _

include hr in
theorem chord {x y u v : ℚ} (p : (short a b).Nonsingular x y) (q : (short a b).Nonsingular u v)
    (H : ¬(x=u ∧ y=(short a b).negY u v)) :
    let m := (short a b).slope x u y v
    let z := (short a b).addX x u m
    ((x:F)-θ)*((u:F)-θ)*((z:F)-θ)=((m:F)*(θ-x)+y)^2 := by
  intro m z
  have e := congrArg (aeval θ) ((short a b).addPolynomial_slope p.1 q.1 H)
  rw [addPolynomial_eq] at e
  rw [show (short a b).slope x u y v=m from rfl,show (short a b).addX x u m=z from rfl] at e
  simp only [Cubic.toPoly,map_neg,map_mul,map_sub,map_add,map_pow,aeval_C,aeval_X,eq_ratCast] at e
  change θ^3+(a:F)*θ+b=0 at hr
  simp only [short,zero_mul,zero_add,add_zero,sub_zero,neg_zero,Rat.cast_zero,Rat.cast_one,
    Rat.cast_ofNat] at e
  linear_combination -e - hr

include hr in
theorem add (P Q : (short a b).Point) : pointClass hθ (P+Q)=pointClass hθ P*pointClass hθ Q := by
  cases P with
  | zero => change pointClass hθ (0+Q)=1*_; rw [zero_add,one_mul]
  | some x y p =>
    cases Q with
    | zero => change pointClass hθ (_+0)=_*1; rw [add_zero,mul_one]
    | some u v q =>
      by_cases H : x=u ∧ y=(short a b).negY u v
      · rw [Point.add_of_Y_eq H.1 H.2]
        change 1=value hθ x*value hθ u
        rw [H.1,←pow_two,exponent]
      let m := (short a b).slope x u y v
      let z := (short a b).addX x u m
      have hc := chord hr p q H
      have triple : value hθ x*value hθ u*value hθ z=1 := by
        simp only [value,←map_mul,trivial_iff]
        exact ⟨_,hc.symm⟩
      rw [Point.add_some H]
      change value hθ z=_
      apply mul_right_cancel (b:=value hθ z)
      rw [←pow_two,exponent]; exact triple.symm

def hom : (short a b).Point →+ Additive (Classes F) where
  toFun P := Additive.ofMul (pointClass hθ P)
  map_zero' := rfl
  map_add' := add hθ hr

end
end BSDShortCubicKummer

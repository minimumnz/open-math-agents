import BSDPositiveSquareClasses
import BSDShortDescentBound

/-! A positive-norm unit outside the cubic descent image cuts the uniform
two-descent bound by a factor of two. -/
namespace BSDUnitCosetRank
open BSDShortCubicField BSDShortCubicIntegers BSDShortCubicIndex BSDShortCubicRank
open BSDRankZeroIsogenyClass BSDShortDescentBound BSDPositiveSquareClasses BSDIdealSquareSupport
noncomputable section
variable (A B : ℤ) [Fact (Irreducible (f A B))] [(short A B).IsElliptic]

theorem bound (u : (R A B)ˣ) (pos : 0<Algebra.norm ℚ ((u:R A B):F A B))
    (miss : ∀ P : (short A B).Point, ∀ w : R A B, numerator A B P≠(u:R A B)*w^2) :
    2*2^Module.finrank ℤ (short A B).Point ≤ 2^(exceptional A B).card*
      (Nat.card (TwoClasses (R A B))*2^NumberField.Units.rank (F A B)) := by
  classical
  let H := (descent A B).range
  let : Finite H := finite_image A B
  let pick (i : H) := Classical.choose i.prop
  have rep (i : H) : descent A B (pick i)=i.val := Classical.choose_spec i.prop
  let c := Additive.ofMul (cls (u:R A B) u.ne_zero)
  have out : c∉H := by
    rintro ⟨P,e⟩
    have eq : cls (numerator A B P) (numerator_ne A B P)=cls (u:R A B) u.ne_zero :=
      (class_eq A B P).trans (show BSDShortCubicKummer.pointClass (diff_ne_zero A B) P=_ from e)
    obtain ⟨w,hw⟩ := (eq_unit_iff _ u).mp eq
    exact miss P w hw
  let unit (b : Bool) : (R A B)ˣ := if b then u else 1
  let z (p : Bool × H) : R A B := (unit p.1:R A B)*numerator A B (pick p.2)
  have nz (p : Bool × H) : z p≠0 := mul_ne_zero (unit p.1).ne_zero (numerator_ne A B _)
  have positive (p : Bool × H) : 0<Algebra.norm ℚ (z p:F A B) := by
    change 0<Algebra.norm ℚ (algebraMap (R A B) (F A B) (_*_))
    rw [map_mul,map_mul]; apply mul_pos _ (norm_pos A B _)
    cases p.1 <;> simp [unit,pos]
  have fac (p : Bool × H) : Factor (exceptional A B) (z p) :=
    factor_unit (unit p.1) (has_factor A B (pick p.2)).some
  have key (p : Bool × H) : Additive.ofMul (cls (z p) (nz p))=(if p.1 then c else 0)+p.2.val := by
    rw [←rep p.2]
    change Additive.ofMul (cls ((unit p.1:R A B)*_) _) = _
    rw [mul_unit (unit p.1) (numerator_ne A B (pick p.2))]
    change Additive.ofMul (cls (unit p.1:R A B) (unit p.1).ne_zero) + Additive.ofMul (cls (numerator A B (pick p.2)) (numerator_ne A B (pick p.2))) = _
    apply congrArg₂ (·+·)
    · cases p.1 <;> simp [unit,c,cls]
    · exact congrArg Additive.ofMul (class_eq A B _)
  have ct := count (K:=F A B) (by rw [field_degree]; decide) (exceptional A B) z nz positive fac
    (fun x y he ↦ disjoint_coset H c out ((key x).symm.trans ((congrArg Additive.ofMul he).trans (key y))))
  change Nat.card (Bool × (descent A B).range)≤_ at ct
  simpa only [Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool,image_card] using ct

end
end BSDUnitCosetRank

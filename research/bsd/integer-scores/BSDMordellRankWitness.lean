import BSDMordellKummer
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Positive-rank certificates from rational points on a pair of Mordell curves.
For integral coordinates the obstruction to a lift is a monic cubic, and may
be detected modulo any positive modulus. -/
namespace BSDMordellRankWitness
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellDescentImage BSDMordellCubicLift
open Polynomial
noncomputable section

def liftPolynomial {R : Type*} [CommRing R] (b x t : R) := t^3-9*x*t^2-108*b

theorem no_lift {b x y : ℤ} (hp : y^2=x^3+b) {q : ℕ} [NeZero q]
    (h : ∀ t : ZMod q, liftPolynomial (b:ZMod q) x t≠0) : ¬ IsCubeAt (b:ℚ) y := by
  rintro ⟨u,v,hy,hv⟩
  have hr : (y:ℚ)^2=(x:ℚ)^3+b := by exact_mod_cast hp
  obtain ⟨hn,_,hx,_⟩ := lift_coordinates hr hy hv
  let t : ℚ := 3/v
  have ht : t≠0 := div_ne_zero (by norm_num) hn
  have H : liftPolynomial (b:ℚ) x t=0 := by
    change (t^3+4*(-27*(b:ℚ)))/t^2=9*x at hx
    have hh := (div_eq_iff (pow_ne_zero 2 ht)).mp hx
    unfold liftPolynomial; linear_combination hh
  let F : ℤ[X] := X^3+(C (-9*x)*X^2+C (-108*b))
  have mon : F.Monic := by
    apply monic_X_pow_add
    compute_degree <;> norm_num
  have root : aeval t F=0 := by
    have za (z : ℤ) : algebraMap ℤ ℚ z=(z:ℚ) := rfl
    simp only [F,map_add,map_mul,map_pow,aeval_X,aeval_C,za,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
    unfold liftPolynomial at H; linear_combination H
  obtain ⟨a,he,_⟩ := exists_integer_of_is_root_of_monic mon root
  change t=(a:ℚ) at he
  rw [he] at H
  have hA : liftPolynomial b x a=0 := by unfold liftPolynomial at *; exact_mod_cast H
  apply h (a:ZMod q)
  unfold liftPolynomial at *
  have HZ := congrArg (Int.castRingHom (ZMod q)) hA
  simpa only [map_sub,map_pow,map_mul,map_ofNat,map_zero,Int.coe_castRingHom] using HZ

private theorem nontrivial_image {b x y : ℚ} (hb : ¬IsSquare b) (hB : ¬IsSquare (-27*b))
    (p : y^2=x^3+b) (w : ¬ IsCubeAt b y) : 1<Nat.card (BSDMordellKummer.hom hb).range := by
  have h0 : b≠0 := fun h ↦ hb (h ▸ ⟨0,by ring⟩)
  have := elliptic h0
  let k := BSDMordellKummer.hom hb
  let P := Point.mk (equation.mpr p)
  have hn : k P≠0 := fun h ↦ w ((BSDMordellKummer.value_one_iff hb).mp h)
  haveI : Nontrivial k.range := ⟨⟨⟨k P,P,rfl⟩,0,fun e ↦ hn (congrArg Subtype.val e)⟩⟩
  haveI : Finite k.range := (BSDMordellKummer.finite_image hb hB).1
  exact Finite.one_lt_card

theorem rank_two_lower {b x y X Y : ℚ} (hb : ¬IsSquare b) (hB : ¬IsSquare (-27*b))
    (p : y^2=x^3+b) (q : Y^2=X^3+(-27*b)) (w : ¬ IsCubeAt b y) (w' : ¬ IsCubeAt (-27*b) Y) :
    2≤Module.finrank ℤ (curve b).toAffine.Point := by
  have hc : ¬IsSquare (-27*(-27*b)) := by rintro ⟨s,hs⟩; apply hb; exact ⟨s/27,by linarith only [hs]⟩
  have A := nontrivial_image hb hB p w
  have B := nontrivial_image hB hc q w'
  have h := BSDMordellKummer.rank_from_classes hb hB
  have hh : 2*2≤3^Module.finrank ℤ (curve b).toAffine.Point := h ▸ Nat.mul_le_mul A B
  by_contra! H
  interval_cases R : Module.finrank ℤ (curve b).toAffine.Point <;> norm_num at hh

theorem integral_rank_two {b x y X Y : ℤ} {p q : ℕ} [NeZero p] [NeZero q]
    (hb : ¬IsSquare (b:ℚ)) (hB : ¬IsSquare (-27*(b:ℚ))) (hp : y^2=x^3+b) (hq : Y^2=X^3+(-27*b))
    (nonroot : ∀ t : ZMod p, liftPolynomial (b:ZMod p) x t≠0)
    (nonroot' : ∀ t : ZMod q, liftPolynomial (-27*(b:ZMod q)) X t≠0) :
    2≤Module.finrank ℤ (curve (b:ℚ)).toAffine.Point := by
  apply rank_two_lower hb hB (x:=(x:ℚ)) (y:=(y:ℚ)) (X:=(X:ℚ)) (Y:=(Y:ℚ))
  · exact_mod_cast hp
  · exact_mod_cast hq
  · exact no_lift hp nonroot
  · simpa using no_lift hq (by simpa using nonroot')

end
end BSDMordellRankWitness

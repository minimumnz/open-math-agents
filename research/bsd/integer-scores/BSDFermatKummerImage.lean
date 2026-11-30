import BSDFermatIntegralDescent
import BSDMordellRankWitness

/-! Bounding a Fermat twist's three-isogeny descent image by units of a quadratic field. -/
namespace BSDFermatKummerImage
open BSDMordellHalfOrder BSDMordellKummer BSDMordellScaling
noncomputable section

def b (k : ℤ) : ℚ := 16*(D k:ℚ)^3

private def transport (k : ℤ) [Fact (Squarefree (D k))] [Fact (D k≠1)] :
    BSDMordellHalfOrder.K k →+* BSDMordellKummer.K (b k) where
  toFun z := ⟨z.re,z.im/(4*(D k:ℚ))⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' _ _ := by ext <;> simp [add_div]
  map_mul' z w := by
    have he : (D k:ℚ)≠0 := by exact_mod_cast (Fact.out : Squarefree (D k)).ne_zero
    ext
    · change (z*w).re=(⟨z.re,z.im/(4*(D k:ℚ))⟩*⟨w.re,w.im/(4*(D k:ℚ))⟩ : QuadraticAlgebra ℚ (b k) 0).re
      rw [QuadraticAlgebra.re_mul,QuadraticAlgebra.re_mul]
      dsimp [b]; field_simp; ring
    · change (z*w).im/(4*(D k:ℚ))=(⟨z.re,z.im/(4*(D k:ℚ))⟩*⟨w.re,w.im/(4*(D k:ℚ))⟩ : QuadraticAlgebra ℚ (b k) 0).im
      rw [QuadraticAlgebra.im_mul,QuadraticAlgebra.im_mul]
      dsimp; field_simp; ring

def unitMap (k : ℤ) [Fact (Squarefree (D k))] [Fact (D k≠1)] : (S k)ˣ →* C (b k) :=
  (QuotientGroup.mk' (cubes (b k))).comp
    (Units.map ((transport k).comp (algebraMap (S k) (BSDMordellHalfOrder.K k))).toMonoidHom)

theorem exponent {a : ℚ} (u : C a) : u^3=1 := by
  obtain ⟨w,rfl⟩ := QuotientGroup.mk_surjective u
  rw [←QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨w,rfl⟩

theorem map_of_cube {R G : Type*} [CommMonoid R] [CommGroup G] (f : Rˣ →* G)
    (hf : ∀ g : G, g^3=1) {u e : Rˣ} {v : R} (h : (u:R)=(e:R)*v^3) : f u=f e := by
  have hu : IsUnit v := (isUnit_pow_iff (by decide : 3≠0)).mp (isUnit_of_mul_isUnit_right (h ▸ u.isUnit))
  have he : u=e*hu.unit^3 := Units.ext (by simpa only [Units.val_mul,Units.val_pow_eq_pow_val,hu.unit_spec] using h)
  rw [he,map_mul,map_pow,hf,mul_one]

variable (k : ℤ) [Fact (Squarefree (D k))] [Fact (D k≠1)]

theorem unit_representative (hb : ¬IsSquare (b k))
    (hc : Nat.Coprime 3 (NumberField.classNumber (BSDMordellHalfOrder.K k)))
    {x y : ℚ} (p : y^2=x^3+b k) : ∃ u, value hb y=unitMap k u := by
  obtain ⟨u,v,h⟩ := BSDFermatIntegralDescent.unit_class k hc p
  have he : (D k:ℚ)≠0 := by exact_mod_cast (Fact.out : Squarefree (D k)).ne_zero
  have h' : (⟨y,1⟩ : BSDMordellKummer.K (b k)) =
      (transport k ((u:S k):BSDMordellHalfOrder.K k))*(transport k v)^3 := by
    rw [←map_pow,←map_mul,←h]
    ext <;> simp [transport,he]
  exact ⟨u,map_of_cube (QuotientGroup.mk' (cubes (b k))) exponent (e:=Units.map
    ((transport k).comp (algebraMap (S k) (BSDMordellHalfOrder.K k))).toMonoidHom u) h'⟩

theorem size_le (hb : ¬IsSquare (b k)) (hc : Nat.Coprime 3 (NumberField.classNumber (BSDMordellHalfOrder.K k)))
    (T : Finset (C (b k))) (one_mem : 1∈T) (units : ∀ u, unitMap k u∈T) :
    Nat.card (hom hb).range ≤ T.card := by
  classical
  have covers (z : (hom hb).range) : Additive.toMul z.val∈T := by
    obtain ⟨z,P,rfl⟩ := z
    cases P with
    | zero => exact one_mem
    | some x y hp =>
      obtain ⟨u,hu⟩ := unit_representative k hb hc (BSDMordellScaling.equation.mp hp.1)
      change value hb y∈T
      rw [hu]; exact units u
  let f (z : (hom hb).range) : T := ⟨_,covers z⟩
  have hi : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (fun z : T ↦ (z : C (b k))) h)
  simpa using Nat.card_le_card_of_injective f hi

end
end BSDFermatKummerImage

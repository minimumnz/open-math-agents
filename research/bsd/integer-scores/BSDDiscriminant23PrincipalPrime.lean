import BSDDiscriminant23SexticIntegers
import BSDDiscriminant23Local
import BSDDiscriminant23Quadratic

/-! A root of the cubic at an unramified split prime implies principal representation. -/
namespace BSDDiscriminant23PrincipalPrime
open BSDDiscriminant23Generator BSDDiscriminant23SexticIntegers BSDDiscriminant23Quadratic
open NumberField Polynomial BSDDiscriminant23Forms BSDLevel92Theta
open scoped NumberField
noncomputable section

theorem prime_norm (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : sextic a=0) :
    ∃ b : 𝓞 L, (Algebra.norm ℤ b).natAbs=p := by
  let : IsPrincipalIdealRing (𝓞 L) := BSDDiscriminant23SexticIntegers.principal
  let m := integralPowerBasis.lift a (by
    rw [integralPowerBasis_gen,minpoly_z]
    simpa only [sextic,map_add,map_mul,map_pow,map_ofNat,map_one,aeval_X] using ha)
  have surj : Function.Surjective m.toRingHom := fun x ↦ ⟨(x.val:𝓞 L),by simp⟩
  let I := RingHom.ker m.toRingHom
  have eq := Nat.card_congr (RingHom.quotientKerEquivOfSurjective surj).toEquiv
  have normI : I.absNorm=p := by
    change Nat.card ((𝓞 L) ⧸ I)=_
    rw [eq,Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨b,hb⟩ := (show I.IsPrincipal from inferInstance).principal
  rw [hb,Ideal.absNorm_span_singleton] at normI
  exact ⟨b,normI⟩

theorem principal_of_root (p : ℕ) [Fact p.Prime] (h2 : p≠2) (h23 : p≠23)
    (sq : IsSquare (-23:ZMod p)) (rt : ∃ x : ZMod p, x^3-x-1=0) : Represents V p := by
  obtain ⟨a,ha⟩ := (BSDDiscriminant23Local.root_iff p h2 h23).mpr ⟨sq,rt⟩
  obtain ⟨b,hb⟩ := prime_norm p a ha
  let wL := quadRoot generator
  let emb : K →ₐ[ℚ] L := QuadraticAlgebra.lift
    ⟨wL,by rw [Algebra.smul_def,Algebra.smul_def]; simp only [map_neg,map_ofNat,map_one,mul_one,one_mul]
           dsimp [wL]; linear_combination quadratic_eq generator generator_eq⟩
  let : Algebra K L := emb.toRingHom.toAlgebra
  let : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q ↦ (emb.commutes q).symm
  let : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  let c := RingOfIntegers.norm K b
  have n : Algebra.norm ℤ c=Algebra.norm ℤ b := by
    apply Int.cast_injective (α:=ℚ)
    rw [Algebra.coe_norm_int,Algebra.coe_norm_int]
    change Algebra.norm ℚ (Algebra.norm K (b:L))=_
    exact Algebra.norm_norm ..
  rw [←hb,←n]
  exact represents_norm c

end
end BSDDiscriminant23PrincipalPrime

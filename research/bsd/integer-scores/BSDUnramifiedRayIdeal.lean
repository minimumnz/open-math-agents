import Mathlib
import ClassFieldTheory.AlgebraicNumberTheory.RayClass.Ideal

/-! A principal prime of a totally imaginary number field lies in the principal ray subgroup at the unit modulus. -/
namespace BSDUnramifiedRayIdeal
variable {K : Type} [Field K] [NumberField K]
open NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors
noncomputable section

def modulus (K : Type) [Field K] [NumberField K] : RayClass.Modulus K := RayClass.Modulus.narrowOfFinite 0

theorem away (v : HeightOneSpectrum (𝓞 K)) : v ∉ (modulus K).finitePart.support := by
  change v ∉ (0:RayClass.FiniteModulus K).support
  simp

theorem principal (no_real : ∀ v : NumberField.InfinitePlace K, ¬v.IsReal) (v : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) (h : v.asIdeal=Ideal.span {a}) :
    RayClass.primeToModulusIdeal (modulus K) v (away v) ∈ RayClass.principalRayIdealSubgroup (modulus K) := by
  have nz : a≠0 := by
    rintro rfl; apply v.ne_bot; simpa using h
  have fieldnz : (a:K)≠0 := by exact_mod_cast nz
  let x := Units.mk0 (a:K) fieldnz
  apply (RayClass.mem_principalRayIdealSubgroup_iff ..).mpr
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · apply (RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff ..).mpr
    exact fun v _ ↦ (no_real v.1 v.2).elim
  · exact fun v hv ↦ (away v hv).elim
  · apply Units.ext
    change (toPrincipalIdeal (𝓞 K) K x : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)=
      (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    rw [coe_toPrincipalIdeal,h,FractionalIdeal.coeIdeal_span_singleton]
    rfl

end
end BSDUnramifiedRayIdeal

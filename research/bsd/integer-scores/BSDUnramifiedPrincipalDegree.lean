import BSDUnramifiedRayIdeal
import ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.IdealNormArtinExactness
import ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.AbelianConductorExactness

/-! Principal finite primes split in an everywhere unramified abelian extension of a
totally imaginary number field. We apply Yamaguchi's conductor and ideal norm theorems
at the unit modulus. -/
namespace BSDUnramifiedPrincipalDegree
open NumberField IsDedekindDomain GlobalClassFieldTheory GlobalClassFields IdealClassFieldTheory
open BSDUnramifiedRayIdeal
open scoped NumberField

theorem degree_one {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (no_real : ∀ v : InfinitePlace K, ¬v.IsReal)
    (unramified : ∀ P : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal)
    (v : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) (ha : v.asIdeal = Ideal.span {a}) :
    v.asIdeal.inertiaDegIn (𝓞 L) = 1 := by
  have zero := (ideleClassNorm_narrowFiniteConductor_eq_zero_iff_all_finitePlaces_unramified
    (K := K) (L := L)).mpr unramified
  have defines := ideleClassNorm_narrowFiniteConductor_isDefiningModulus (K := K) (L := L)
  rw [zero] at defines
  have localU := chosenFinitePlaceIsUnramified_of_isUnramifiedAt (K := K) (L := L) v (unramified _)
  have mem := BSDUnramifiedRayIdeal.principal no_real v a ha
  have normMem : RayClass.primeToModulusIdeal (modulus K) v (away v) ∈
      RayClass.idealNormSubgroup (L := L) (modulus K) :=
    (show RayClass.principalRayIdealSubgroup (modulus K) ≤ _ from le_sup_right) mem
  have dvd := (unramifiedPrime_pow_mem_idealNormSubgroup_iff_inertiaDegree_dvd
    (K := K) (L := L) (modulus K) defines v (away v) localU 1).mp (by simpa using normMem)
  exact Nat.dvd_one.mp dvd

end BSDUnramifiedPrincipalDegree

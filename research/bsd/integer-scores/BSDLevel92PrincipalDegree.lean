import BSDDiscriminant23PrimeIdeal

/-! The local-to-global argument for 92b1 uses only the principal-prime splitting
case of unramified class field theory. Its hypothesis uses Mathlib's prime ideals
and residue degrees. -/
namespace BSDLevel92PrincipalDegree
open NumberField IsDedekindDomain
open BSDDiscriminant23Quadratic BSDDiscriminant23SexticIntegers BSDDiscriminant23PrimeIdeal
open scoped NumberField
noncomputable section

abbrev PrincipalDegree : Prop :=
  ∀ {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L],
    (∀ v : InfinitePlace K, ¬v.IsReal) →
    (∀ P : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal) →
    ∀ (v : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K), v.asIdeal = Ideal.span {a} →
      v.asIdeal.inertiaDegIn (𝓞 L) = 1

theorem principal_splits (degree_one : PrincipalDegree) (p : ℕ) [Fact p.Prime]
    (hp : BSDDiscriminant23Forms.Represents BSDLevel92Theta.V p) : BSDLevel92Splitting.HasRoot p := by
  let : IsAbelianGalois K L := BSDDiscriminant23Galois.abelian
  obtain ⟨v,a,ha,hn⟩ := represented_prime p Fact.out hp
  apply root_of_degree_one p v hn
  exact degree_one (K := K) (L := L) no_real
    (fun P ↦ BSDDiscriminant23Unramified.unramified P.asIdeal) v a ha

private instance : (BSDRankZeroIsogenyClass.short (-1) 1).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [BSDRankZeroIsogenyClass.short, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem weakBSD_of_principal_degree (degree_one : PrincipalDegree) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankZeroIsogenyClass.short (-1) 1) :=
  BSDLevel92SplitEuler.weakBSD fun p _ _ _ _ h ↦ principal_splits degree_one p h

end
end BSDLevel92PrincipalDegree

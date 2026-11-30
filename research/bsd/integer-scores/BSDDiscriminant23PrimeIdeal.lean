import BSDDiscriminant23Galois
import BSDLevel92SplitEuler

/-! Principal representation and the residue degree needed for a cubic root modulo p. -/
namespace BSDDiscriminant23PrimeIdeal
open BSDDiscriminant23Generator BSDDiscriminant23Quadratic BSDDiscriminant23SexticIntegers
open BSDDiscriminant23Unramified BSDDiscriminant23Forms BSDLevel92Theta BSDBinaryTheta
open IsDedekindDomain NumberField
open scoped NumberField
noncomputable section
local instance : IsAbelianGalois K L := BSDDiscriminant23Galois.abelian

theorem no_real (v : InfinitePlace K) : ¬v.IsReal := by
  intro real
  let e := InfinitePlace.embedding_of_isReal real
  have h := congrArg e BSDDiscriminant23Quadratic.w_eq
  simp only [map_add,map_sub,map_pow,map_ofNat,map_zero] at h
  nlinarith [sq_nonneg (2*e w-1)]

theorem represented_prime (p : ℕ) (hp : p.Prime) (repr : Represents V p) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K), v.asIdeal=Ideal.span {a} ∧ v.asIdeal.absNorm=p := by
  obtain ⟨⟨x,y⟩,xy⟩ := repr
  let a := (x:𝓞 K)+y*wi
  let I := Ideal.span {a}
  have n : Algebra.norm ℤ a=(p:ℤ) := by
    apply Int.cast_injective (α:=ℚ)
    rw [Algebra.coe_norm_int,BSDDiscriminant23Quadratic.norm]
    have val : (a:K)=⟨(x:ℚ),(y:ℚ)⟩ := by
      change (algebraMap (𝓞 K) K) ((x:𝓞 K)+y*wi)=_
      rw [map_add,map_mul,map_intCast,map_intCast]
      change (x:K)+(y:K)*w=_
      have ci (u : ℤ) : (u:K)=QuadraticAlgebra.C (a:=(-6:ℚ)) (b:=1) (u:ℚ) := by rw [QuadraticAlgebra.C_eq_algebraMap,map_intCast]
      rw [ci x,ci y]; ext <;> simp [w]
    rw [val]
    change (x:ℚ)^2+x*y+6*y^2=_
    simp only [value,V,one_mul] at xy; exact_mod_cast xy
  have normI : I.absNorm=p := by change (Ideal.span {a}).absNorm=p; rw [Ideal.absNorm_span_singleton,n]; rfl
  have pi : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm (normI ▸ (Nat.prime_iff.mp hp).irreducible)
  have nz : I≠⊥ := by intro e; rw [e,Ideal.absNorm_bot] at normI; exact hp.ne_zero normI.symm
  exact ⟨⟨I,pi,nz⟩,a,rfl,normI⟩

theorem root_of_degree_one (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    (hn : v.asIdeal.absNorm=p) (hd : v.asIdeal.inertiaDegIn (𝓞 L)=1) :
    BSDLevel92Splitting.HasRoot p := by
  obtain ⟨Q⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  have f := Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q.val (L ≃ₐ[K] L)
  have qn := Ideal.absNorm_pow_inertiaDeg v.asIdeal Q.val
  rw [←f,hd,pow_one,hn] at qn
  exact BSDDiscriminant23SexticClass.quotient_root (cubicRoot z) (cubic_eq z eqn) Q.val p Fact.out qn.symm

end
end BSDDiscriminant23PrimeIdeal

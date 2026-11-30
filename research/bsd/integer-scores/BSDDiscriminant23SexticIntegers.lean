import BSDDiscriminant23Generator
import BSDDiscriminant23SexticClass

/-! The sextic power order has absolute discriminant 23³, which forces class number one. -/
namespace BSDDiscriminant23SexticIntegers
open BSDDiscriminant23Generator Polynomial NumberField Module
open scoped NumberField Matrix
noncomputable section
abbrev L := BSDDiscriminant23Generator.Field

def z : 𝓞 L := ⟨generator,⟨sextic (X:ℤ[X]),by unfold sextic; apply monic_X_pow_add; compute_degree; norm_num,
  by simpa only [sextic,eval₂_X,eval₂_add,eval₂_pow,eval₂_mul,eval₂_one,eval₂_ofNat] using generator_eq⟩⟩

theorem eqn : sextic z=0 := by
  apply Subtype.ext
  change sextic generator=0
  exact generator_eq

private def u {R : Type*} [CommRing R] (x : R) := x^4+2*x^3+3*x^2+2*x+1
private def du {R : Type*} [CommRing R] (x : R) := 6*x^5+15*x^4+20*x^3+15*x^2+10*x+3

private theorem unit : IsUnit (u z) := by
  refine isUnit_iff_exists_inv.mpr ⟨4+3*z+5*z^2+4*z^3+2*z^4,?_⟩
  have h := eqn
  dsimp [u]; unfold sextic at h
  linear_combination (3+2*z+2*z^2)*h

private theorem derivative_norm : (Algebra.norm ℚ (du generator))^2=(23:ℚ)^6 := by
  have g := generator_eq
  have q := quadratic_eq generator g
  let d := 2*quadRoot generator-1
  have ds : d^2= -23 := by dsimp [d]; linear_combination 4*q
  have normd := congrArg (Algebra.norm ℚ) ds
  rw [map_pow,show (-23:L)=algebraMap ℚ L (-23) by simp,Algebra.norm_algebraMap,field_degree] at normd
  have unitInt := Int.isUnit_eq_one_or (unit.map (Algebra.norm ℤ))
  have un : (Algebra.norm ℚ (u generator))^2=1 := by
    have cast := Algebra.coe_norm_int (u z)
    change ((Algebra.norm ℤ (u z):ℤ):ℚ)=Algebra.norm ℚ (u generator) at cast
    rw [←cast]; obtain e|e := unitInt <;> rw [e] <;> norm_num
  have de : du generator=d*u generator := by
    dsimp [du,d,u,quadRoot]; unfold sextic at g
    linear_combination -(4+10*generator+6*generator^2+4*generator^3)*g
  rw [de,map_mul,mul_pow,normd,un]; norm_num

private abbrev pb := AdjoinRoot.powerBasis irreducible.ne_zero
private abbrev I := Fin pb.dim
private def powers (i : I) : 𝓞 L := z^i.val

theorem order_discriminant : |Algebra.discr ℤ powers|=23^3 := by
  let canon : Algebra ℚ L := inferInstance
  let : Algebra ℚ L := AdjoinRoot.instAlgebra poly
  have same : (AdjoinRoot.instAlgebra poly : Algebra ℚ L)=canon := Subsingleton.elim _ _
  have m : minpoly ℚ generator=poly := by
    have h := AdjoinRoot.minpoly_root irreducible.ne_zero
    rw [monic.leadingCoeff] at h
    simpa [generator] using h
  have ev : aeval generator poly.derivative=du generator := by
    have dpoly : poly.derivative=du X := by
      unfold poly sextic du; simp [derivative_add,derivative_mul,derivative_pow,derivative_ofNat,map_ofNat]; ring
    rw [dpoly]
    simp only [du,map_add,map_mul,map_pow,map_ofNat,aeval_X]
  have tr : (Algebra.traceMatrix ℤ powers).map (Int.castRingHom ℚ)= Algebra.traceMatrix ℚ pb.basis := by
    ext i j
    rw [Matrix.map_apply,Algebra.traceMatrix_apply,Algebra.traceForm_apply,Algebra.traceMatrix_apply,Algebra.traceForm_apply]
    change ((Algebra.trace ℤ _ (powers i*powers j):ℤ):ℚ)=_
    rw [Algebra.coe_trace_int,PowerBasis.basis_eq_pow,PowerBasis.basis_eq_pow,AdjoinRoot.powerBasis_gen]
    rfl
  have cast : ((Algebra.discr ℤ powers:ℤ):ℚ)=Algebra.discr ℚ pb.basis := by
    change (Int.castRingHom ℚ) (Algebra.traceMatrix ℤ powers).det=_
    rw [RingHom.map_det]; change ((Algebra.traceMatrix ℤ powers).map (Int.castRingHom ℚ)).det=_
    rw [tr]; rfl
  have ex := Algebra.discr_powerBasis_eq_norm ℚ pb
  rw [ex,field_degree,AdjoinRoot.powerBasis_gen] at cast
  change _= (-1:ℚ)^(6*(6-1)/2)*(Algebra.norm ℚ (aeval generator (minpoly ℚ generator).derivative)) at cast
  rw [m,ev] at cast
  norm_num at cast
  have sq : (Algebra.discr ℤ powers)^2=(23:ℤ)^6 := by
    exact_mod_cast (show ((Algebra.discr ℤ powers:ℤ):ℚ)^2=(23:ℚ)^6 by
      rw [cast,neg_sq]
      change (@Algebra.norm ℚ L _ _ (AdjoinRoot.instAlgebra poly) (du generator))^2=_
      rw [same]; exact derivative_norm)
  have ab := sq_abs (Algebra.discr ℤ powers)
  nlinarith [abs_nonneg (Algebra.discr ℤ powers)]

private def ib : Basis I ℤ (𝓞 L) := (RingOfIntegers.basis L).reindex (Basis.indexEquiv (integralBasis L) pb.basis)

private theorem index_eq : Algebra.discr ℤ powers=(ib.toMatrix powers).det^2*NumberField.discr L := by
  let M := ib.toMatrix powers
  have eq : ((ib : I → 𝓞 L) ᵥ* M.map (algebraMap ℤ (𝓞 L)))=powers := by
    funext j
    simpa only [M,Matrix.vecMul,dotProduct,Matrix.map_apply,Algebra.smul_def,mul_comm] using
      ib.sum_toMatrix_smul_self powers j
  have e := Algebra.discr_of_matrix_vecMul (ib : I → 𝓞 L) M
  rw [eq,NumberField.discr_eq_discr _ ib] at e
  exact e

theorem field_discriminant_bound : |NumberField.discr L|≤23^3 := by
  have e := index_eq
  have dv : |NumberField.discr L| ∣ (23:ℤ)^3 := by
    rw [←order_discriminant,e,abs_mul]; exact dvd_mul_left _ _
  exact Int.le_of_dvd (by norm_num) dv

theorem principal : IsPrincipalIdealRing (𝓞 L) :=
  BSDDiscriminant23SexticClass.principal (cubicRoot z) (cubic_eq z eqn) field_degree field_discriminant_bound

private theorem index_unit : IsUnit (ib.toMatrix powers).det := by
  have low := NumberField.abs_discr_ge (K:=L) (by rw [field_degree]; decide)
  rw [field_degree] at low
  have pi : (9/4:ℝ) ≤ 3*Real.pi/4 := by linarith [Real.pi_gt_three]
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/4) pi 6
  have big : (23:ℤ)< |NumberField.discr L| := by
    exact_mod_cast (show (23:ℝ)< ((|NumberField.discr L|:ℤ):ℝ) by linarith)
  let k := |(ib.toMatrix powers).det|
  have eq := order_discriminant
  rw [index_eq,abs_mul,abs_pow] at eq
  change k^2*|NumberField.discr L|=23^3 at eq
  have hk : 0≤k := abs_nonneg _
  have bound : k<23 := by
    by_contra! no
    have sq : (23:ℤ)^2≤k^2 := by exact pow_le_pow_left₀ (by decide) no 2
    have b := mul_le_mul_of_nonneg_right sq (abs_nonneg (NumberField.discr L))
    nlinarith
  have dv : k∣(23:ℤ)^3 := ⟨k*|NumberField.discr L|,by rw [←eq]; ring⟩
  have one : k=1 := by interval_cases k <;> norm_num at *
  exact Int.isUnit_iff_abs_eq.mpr one

def integralPowerBasis : PowerBasis ℤ (𝓞 L) := by
  have h := (Basis.is_basis_iff_det ib).mpr index_unit
  exact ⟨z,pb.dim,Basis.mk h.1 h.2.ge,fun i ↦ by rw [Basis.mk_apply]; rfl⟩

theorem integralPowerBasis_gen : integralPowerBasis.gen=z := rfl

theorem minpoly_z : minpoly ℤ z=sextic X := by
  have m : (sextic (X:ℤ[X])).Monic := by unfold sextic; apply monic_X_pow_add; compute_degree; norm_num
  have vanish : aeval z (sextic (X:ℤ[X]))=0 := by
    simpa only [sextic,map_add,map_pow,map_mul,map_one,map_ofNat,aeval_X] using eqn
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral z)) m (minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral z) vanish) ?_).symm
  change _ ≤ (minpoly ℤ integralPowerBasis.gen).natDegree
  rw [integralPowerBasis.natDegree_minpoly]
  change _≤pb.dim
  rw [AdjoinRoot.powerBasis_dim,degree]
  unfold sextic; compute_degree!

end
end BSDDiscriminant23SexticIntegers

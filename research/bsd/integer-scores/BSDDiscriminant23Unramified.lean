import BSDDiscriminant23PrincipalPrime

/-! The explicit sextic field is an everywhere finitely unramified cubic extension of
the quadratic field of discriminant −23. -/
namespace BSDDiscriminant23Unramified
open BSDDiscriminant23Generator BSDDiscriminant23SexticIntegers BSDDiscriminant23Quadratic
open NumberField Module IsDedekindDomain
open scoped NumberField Matrix
noncomputable section

def embedding : K →ₐ[ℚ] L := QuadraticAlgebra.lift
  ⟨quadRoot generator,by
    rw [Algebra.smul_def,Algebra.smul_def]; simp only [map_neg,map_ofNat,map_one,mul_one,one_mul]
    linear_combination quadratic_eq generator generator_eq⟩

instance : Algebra K L := embedding.toRingHom.toAlgebra
instance : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q ↦ (embedding.commutes q).symm
instance : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L

theorem relative_degree : Module.finrank K L=3 := by
  have h := Module.finrank_mul_finrank ℚ K L
  rw [field_degree] at h
  have d : Module.finrank ℚ K=2 := QuadraticAlgebra.finrank_eq_two ..
  rw [d] at h; omega

theorem sextic_discriminant : (NumberField.discr L).natAbs=23^3 := by
  have e := NumberField.discr_eq_discr L integralPowerBasis.basis
  have h : |NumberField.discr L|=23^3 := by
    rw [←e,PowerBasis.coe_basis]
    exact order_discriminant
  exact_mod_cast (show ((NumberField.discr L).natAbs:ℤ)=23^3 by rwa [Int.natCast_natAbs])

private def vectors : Fin 2 → 𝓞 K := ![1,wi]
private def ib := (RingOfIntegers.basis K).reindex
  (Basis.indexEquiv (integralBasis K) (QuadraticAlgebra.basis (-6:ℚ) 1))

private theorem discr_vec : Algebra.discr ℤ vectors= -23 := by
  have m : (Algebra.traceMatrix ℤ vectors).map (Int.castRingHom ℚ)= !![(2:ℚ),1;1,-11] := by
    ext i j
    rw [Matrix.map_apply,Algebra.traceMatrix_apply,Algebra.traceForm_apply]
    change ((Algebra.trace ℤ (𝓞 K) (vectors i*vectors j):ℤ):ℚ)=_
    rw [Algebra.coe_trace_int,BSDDiscriminant23Quadratic.trace]
    fin_cases i <;> fin_cases j
    · change (2:ℚ)*(1*1:K).re+(1*1:K).im=2; rw [one_mul]; change (2:ℚ)*1+0=2; norm_num
    · change (2:ℚ)*(1*w:K).re+(1*w:K).im=1; rw [one_mul]; norm_num [w]
    · change (2:ℚ)*(w*1:K).re+(w*1:K).im=1; rw [mul_one]; norm_num [w]
    · change (2:ℚ)*(w*w:K).re+(w*w:K).im= -11; norm_num [w]
  apply Int.cast_injective (α:=ℚ)
  change (Int.castRingHom ℚ) (Algebra.traceMatrix ℤ vectors).det=_
  rw [RingHom.map_det]
  change ((Algebra.traceMatrix ℤ vectors).map (Int.castRingHom ℚ)).det=_
  rw [m,Matrix.det_fin_two]; norm_num

theorem quadratic_discriminant : NumberField.discr K= -23 := by
  let A := ib.toMatrix vectors
  have eq : ((ib : Fin 2 → 𝓞 K) ᵥ* A.map (algebraMap ℤ (𝓞 K)))=vectors := by
    funext j
    simpa only [A,Matrix.vecMul,dotProduct,Matrix.map_apply,Algebra.smul_def,mul_comm] using
      ib.sum_toMatrix_smul_self vectors j
  have h := Algebra.discr_of_matrix_vecMul (ib : Fin 2 → 𝓞 K) A
  rw [eq,discr_vec,NumberField.discr_eq_discr _ ib] at h
  have sf := (show Prime (23:ℤ) by norm_num).squarefree
  have u := sf A.det ⟨-NumberField.discr K,by linear_combination -h⟩
  rcases Int.isUnit_eq_one_or u with e|e <;> rw [e] at h <;> linarith

theorem different : differentIdeal (𝓞 K) (𝓞 L)=⊤ := by
  have h := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  rw [sextic_discriminant,quadratic_discriminant,relative_degree] at h

  norm_num at h; exact h

theorem unramified (P : Ideal (𝓞 L)) [P.IsPrime] : Algebra.IsUnramifiedAt (𝓞 K) P := by
  apply (not_dvd_differentIdeal_iff (A:=𝓞 K) (B:=𝓞 L)).mp
  rw [different,Ideal.dvd_iff_le]
  exact fun h ↦ (inferInstance : P.IsPrime).ne_top (top_le_iff.mp h)

end
end BSDDiscriminant23Unramified

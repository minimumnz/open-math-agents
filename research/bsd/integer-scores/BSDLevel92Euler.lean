import BSDUnitC4
import BSDOddThetaFricke

/-! The curve y² = x³ − x + 1 has split multiplicative reduction at 23.
Its local power series is the geometric series with all coefficients one. -/
namespace BSDLevel92Euler
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain NumberField Polynomial BSDRankZeroIsogenyClass
noncomputable section

private def model (T : Type*) [Ring T] : WeierstrassCurve T := ⟨0,0,0,-1,1⟩

private theorem char_local {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (hz : (23:ResidueField R)=0)
    [(WeierstrassCurve.map (model R) (algebraMap R K)).IsElliptic] :
    ((model R).map (algebraMap R K)).localPolynomial R=1-X := by
  let W := model R
  let E := W.map (algebraMap R K)
  have disc : W.Δ= -368 := by norm_num [W,model,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
  have c4 : W.c₄=48 := by norm_num [W,model,WeierstrassCurve.c₄,b₂,b₄]
  have cu : IsUnit W.c₄ := by
    rw [←residue_ne_zero_iff_isUnit,c4,map_ofNat]; intro e
    have impossible : (1:ResidueField R)=0 := by linear_combination 12*e-25*hz
    exact one_ne_zero impossible
  let : IsMinimal R E := BSDUnitC4.minimal W cu
  have dv : valuation K (IsDiscreteValuationRing.maximalIdeal R) E.Δ<1 := by
    change valuation K _ (W.map _).Δ < 1
    rw [map_Δ]; apply (valuation_lt_one_iff_mem _ _).mpr
    apply (residue_eq_zero_iff _).mp; rw [disc,map_neg,map_ofNat]; linear_combination -16*hz
  have cv : valuation K (IsDiscreteValuationRing.maximalIdeal R) E.c₄=1 := by
    change valuation K _ (W.map _).c₄=1; rw [map_c₄]
    exact (OMABridge.val_eq_one_iff_exists_unit (R:=R) _).mpr ⟨cu.unit,rfl⟩
  have mult : E.HasMultiplicativeReduction R := ⟨dv,cv⟩
  have im : integralModel R E=W := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K); exact baseChange_integralModel_eq R E
  apply BSDUnitC4.split_polynomial E
  refine { toHasMultiplicativeReduction := mult, splitMultiplicativeReduction := ?_ }
  rw [im]
  have poly : ((C W.c₄*X^2+C (W.a₁*W.c₄)*X-C (54*W.b₆-3*W.b₂*W.b₄+W.a₂*W.c₄)).map
      (algebraMap R (ResidueField R))) = C (48:ResidueField R)*((X-C 4)*(X-C (-4))) := by
    have b : (216:ResidueField R)=48*16 := by linear_combination -24*hz
    have t : 54*W.b₆-3*W.b₂*W.b₄+W.a₂*W.c₄=216 := by norm_num [W,model,WeierstrassCurve.c₄,b₂,b₄,b₆]
    rw [t,show W.a₁=0 from rfl,c4,zero_mul,map_zero,zero_mul,add_zero]
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_ofNat,map_ofNat,map_neg]
    have H := congrArg (C : ResidueField R →+* (ResidueField R)[X]) b
    simp only [map_mul,map_ofNat] at H; linear_combination -H
  rw [poly]; exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).C_mul _

private def place : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨23,by decide⟩

theorem local_polynomial : ((short (-1) 1).baseChange (place.adicCompletion ℚ)).localPolynomial
    (place.adicCompletionIntegers ℚ)=1-X := by
  let R := place.adicCompletionIntegers ℚ
  let K := place.adicCompletion ℚ
  have hπ : IsLocalRing.maximalIdeal R=Ideal.span {(23:R)} := OMACM2.cm2F_maximalIdeal_adicCompletionIntegers_symm ⟨23,by decide⟩
  have hz : (23:ResidueField R)=0 := by
    rw [←map_ofNat (residue R),residue_eq_zero_iff,hπ,Ideal.mem_span_singleton]
  have eq : (short (-1) 1).baseChange K=(model R).map (algebraMap R K) := by
    ext <;> simp [short,model,WeierstrassCurve.baseChange]
  let : ((model R).map (algebraMap R K)).IsElliptic := by
    let inclusion : ℚ →+* K := algebraMap ℚ K
    let : CharZero K := charZero_of_injective_ringHom inclusion.injective
    rw [isElliptic_iff,isUnit_iff_ne_zero,map_Δ]; norm_num [model,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
  rw [eq]; exact char_local hz

theorem prime_power (k : ℕ) : (short (-1) 1).LFunction (23^k)=1 := by
  let E := short (-1) 1
  let S := (E.baseChange (place.adicCompletion ℚ)).localPowerSeries (place.adicCompletionIntegers ℚ)
  have h (j : ℕ) : E.LFunction (23^j)=PowerSeries.coeff j S := by
    let P : Nat.Primes := ⟨23,by decide⟩
    change E.LFunction (P.val^j)=_
    apply (OMABridge.LFunction_prime_pow E P j).trans
    dsimp only [S]
    congr 2 <;> (ext <;> simp [E,short,WeierstrassCurve.baseChange,Affine.baseChange] <;> rfl)
  have prod : ((1-X:Polynomial ℤ):PowerSeries ℤ)*S=1 := by
    dsimp only [S,E,localPowerSeries]; rw [local_polynomial,mul_comm]; apply PowerSeries.invOfUnit_mul; simp
  have coeff := OMABridge.coeff_of_quadratic_mul_eq_one 1 0 S (by simpa using prod)
  rw [h]
  induction k using Nat.twoStepInduction with
  | zero => exact coeff.1
  | one => exact coeff.2.1
  | more j _ ih => simpa [ih] using coeff.2.2 j

theorem coefficient_23 (n : ℕ) : (short (-1) 1).LFunction (23*n)=(short (-1) 1).LFunction n := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  obtain ⟨e,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 23 (by decide)
  have cop : Nat.Coprime 23 m := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 23)).mpr hm
  rw [←mul_assoc,←pow_succ', (OMAHecke.isMultiplicative_LFunction _).map_mul_of_coprime (cop.pow_left _),
    (OMAHecke.isMultiplicative_LFunction _).map_mul_of_coprime (cop.pow_left _),prime_power,prime_power]

end
end BSDLevel92Euler

import BSDModelInvariance
import BSDShortFourierCoefficients

/-! An integral equation with unit c₄ is minimal over a discrete valuation ring. -/
namespace BSDUnitC4
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
noncomputable section
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem minimal (W : WeierstrassCurve R) (unit : IsUnit W.c₄) :
    IsMinimal R (W.map (algebraMap R K)) := by
  let v := IsDiscreteValuationRing.maximalIdeal R
  have vi : valuation K v (algebraMap R K W.c₄)=1 :=
    (OMABridge.val_eq_one_iff_exists_unit (R:=R) _).mpr ⟨unit.unit,rfl⟩
  have hI : IsIntegral R (W.map (algebraMap R K)) := ⟨⟨W,rfl⟩⟩
  have h1 : IsIntegral R ((1:VariableChange K) • W.map (algebraMap R K)) := by simpa using hI
  refine ⟨⟨h1, fun D hD _ ↦ ?_⟩⟩
  obtain ⟨Z,hZ⟩ := hD.integral
  have hu : 1≤valuation K v (D.u:K) := by
    by_contra! h
    have eq := variableChange_c₄ (W.map (algebraMap R K)) D
    rw [hZ] at eq; simp only [WeierstrassCurve.baseChange,map_c₄] at eq
    have orig : algebraMap R K Z.c₄ * (D.u:K)^4=algebraMap R K W.c₄ := by
      rw [eq, mul_right_comm,←mul_pow,Units.inv_mul,one_pow,one_mul]
    have vals := congrArg (valuation K v) orig
    simp only [map_mul,map_pow,vi] at vals
    have bound := mul_le_mul_of_nonneg_right (valuation_le_one (K:=K) v Z.c₄) (show 0≤((valuation K v (D.u:K))^4) from zero_le)
    rw [one_mul,vals] at bound
    exact (not_lt_of_ge bound) (pow_lt_one₀ zero_le h (by decide : 4≠0))
  apply Subtype.coe_le_coe.mp
  rw [valuation_Δ_aux_eq_of_isIntegral,valuation_Δ_aux_eq_of_isIntegral,one_smul,
    variableChange_Δ,map_mul,map_pow,Units.val_inv_eq_inv_val,map_inv₀]
  exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hu))

theorem split_polynomial (E : WeierstrassCurve K) [E.IsElliptic] [IsMinimal R E]
    (hs : E.HasSplitMultiplicativeReduction R) : E.localPolynomial R=1-Polynomial.X := by
  classical
  let C := (E.exists_isMinimal R).choose
  have : IsMinimal R (C • E) := (E.exists_isMinimal R).choose_spec
  have eq := OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1.localPolynomial_eq_of_isMinimal (R:=R) (W:=E) (C:=C)
  have bad : ¬E.HasGoodReduction R := fun h ↦ h.not_hasMultiplicativeReduction R hs.toHasMultiplicativeReduction
  rw [if_neg bad,if_pos hs] at eq
  exact eq.symm

end
end BSDUnitC4

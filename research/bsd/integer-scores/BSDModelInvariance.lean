import OMAMW
import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-! Local Euler polynomials and weak BSD are invariant under Weierstrass changes
of variables, including at primes of split or nonsplit multiplicative reduction. -/

open WeierstrassCurve Polynomial IsLocalRing

namespace BSDModelInvariance

section Local
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

open Classical in
private noncomputable def minimalPolynomial (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [IsMinimal R W] : Polynomial ℤ :=
  let q : ℤ := Nat.card (ResidueField R)
  let a : ℤ := q+1-(Nat.card (W.reduction R).toAffine.Point)
  if W.HasGoodReduction R then 1-C a*X+C q*X^2
  else if W.HasSplitMultiplicativeReduction R then 1-X
  else if W.HasMultiplicativeReduction R then 1+X else 1

theorem localPolynomial_change (E : WeierstrassCurve K) [E.IsElliptic] (D : VariableChange K) :
    (D • E).localPolynomial R = E.localPolynomial R := by
  classical
  have : (E.minimal R).IsElliptic := by unfold minimal; infer_instance
  let U := ((D • E).exists_isMinimal R).choose * D * (E.exists_isMinimal R).choose⁻¹
  have he : (D • E).minimal R=U • E.minimal R := by simp [U,minimal,mul_smul]
  have eq (W : WeierstrassCurve K) [IsMinimal R W] (h : W=U • E.minimal R) :
      minimalPolynomial R W = minimalPolynomial R (E.minimal R) := by
    subst W
    exact (OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1.localPolynomial_eq_of_isMinimal
      (R:=R) (W:=E.minimal R) (C:=U)).symm
  exact eq _ he

end Local

open IsDedekindDomain NumberField in
theorem LFunction_change {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K)
    [E.IsElliptic] (D : VariableChange K) : (D • E).LFunction = E.LFunction := by
  unfold LFunction
  congr 1
  funext v
  have : (E.baseChange (v.adicCompletion K)).IsElliptic := by change (E.map _).IsElliptic; infer_instance
  unfold localEulerFactor localPowerSeries
  change _ = _
  rw [show (D • E).baseChange (v.adicCompletion K) =
      D.map (algebraMap K (v.adicCompletion K)) • E.baseChange (v.adicCompletion K) by
        exact (map_variableChange ..).symm,localPolynomial_change]

theorem weakBSD_change {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (D : VariableChange K) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (D • E) ↔ WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hr := (WeierstrassCurve.Affine.Point.equivVariableChange E D).toIntLinearEquiv.finrank_eq
  have hL : (D • E).LSeries=E.LSeries := by unfold WeierstrassCurve.LSeries; rw [LFunction_change]
  constructor <;> rintro ⟨L,hm,ho⟩
  · exact ⟨L,⟨hm.1,fun s hs ↦ (hm.2 s hs).trans (congrFun hL s)⟩,ho.trans (by rw [hr])⟩
  · exact ⟨L,⟨hm.1,fun s hs ↦ (hm.2 s hs).trans (congrFun hL s).symm⟩,ho.trans (by rw [hr])⟩


/-- The short integral model with coefficients A and B. -/
def integralShort (A B : ℤ) : WeierstrassCurve.Affine ℚ := ⟨0,0,0,A,B⟩

/-- Every rational model admits a rational change of variables to an integral
short model. The denominator clearing is explicit. -/
theorem exists_integralShort (E : WeierstrassCurve.Affine ℚ) :
    ∃ (D : VariableChange ℚ) (a b : ℤ), D • E = integralShort a b := by
  let W := E.toShortNF • E
  let A := W.a₄
  let B := W.a₆
  let d : ℚ := (A.den:ℚ)*B.den
  have hd : d≠0 := mul_ne_zero (by exact_mod_cast A.den_ne_zero) (by exact_mod_cast B.den_ne_zero)
  let scale : VariableChange ℚ := ⟨(Units.mk0 d hd)⁻¹,0,0,0⟩
  let a : ℤ := A.num*(A.den:ℤ)^3*(B.den:ℤ)^4
  let b : ℤ := B.num*(A.den:ℤ)^6*(B.den:ℤ)^5
  have hA : A*(A.den:ℚ)=A.num := (eq_div_iff (by exact_mod_cast A.den_ne_zero)).mp A.num_div_den.symm
  have hB : B*(B.den:ℚ)=B.num := (eq_div_iff (by exact_mod_cast B.den_ne_zero)).mp B.num_div_den.symm
  refine ⟨scale*E.toShortNF,a,b,?_⟩
  rw [mul_smul]
  change scale • W = _
  ext
  · simp [variableChange_a₁,scale,integralShort]
  · simp [variableChange_a₂,scale,integralShort]
  · simp [variableChange_a₃,scale,integralShort]
  · simp [variableChange_a₄,scale,integralShort,a,d]
    change _*A=_
    rw [← hA]; ring
  · simp [variableChange_a₆,scale,integralShort,b,d]
    change _*B=_
    rw [← hB]; ring

/-- Weak BSD over the rationals is equivalent to weak BSD for all nonsingular
short cubics with integer coefficients. -/
theorem weakBSD_iff_integralShort :
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], WeierstrassCurve.Affine.NumberField.WeakBSD E) ↔
    (∀ (a b : ℤ) [(integralShort a b).IsElliptic],
      WeierstrassCurve.Affine.NumberField.WeakBSD (integralShort a b)) := by
  refine ⟨fun h a b _ ↦ h _,?_⟩
  intro h E _
  obtain ⟨D,a,b,hD⟩ := exists_integralShort E
  have : (integralShort a b).IsElliptic := hD ▸ (inferInstance : (D • E).IsElliptic)
  exact (weakBSD_change E D).mp (hD ▸ h a b)

end BSDModelInvariance

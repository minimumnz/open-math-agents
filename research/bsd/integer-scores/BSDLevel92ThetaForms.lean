import BSDLevel92Sturm
import BSDSerreExpansion

/-! Four explicit weight-two theta expansions imply the differential equation.
The correction terms from the three Serre derivatives cancel algebraically. -/
namespace BSDLevel92ThetaForms
open PowerSeries UpperHalfPlane BSDLevel92Inputs BSDLevel92Finite BSDLevel92Coordinate
open scoped PowerSeries ModularForm MatrixGroups
noncomputable section

abbrev liftSeries := map (Int.castRingHom ℂ)
private theorem lift_derivative (x : ℤ⟦X⟧) :
    liftSeries (derivative ℤ x)=derivative ℂ (liftSeries x) := by
  ext i; simp [liftSeries,coeff_map,coeff_derivative]

private instance : BSDGamma92Index.level.IsArithmetic :=
  inferInstanceAs ((CongruenceSubgroup.Gamma0 92 : Subgroup (GL (Fin 2) ℝ)).IsArithmetic)
private theorem incl : BSDGamma92Index.level≤𝒮ℒ :=
  (CongruenceSubgroup.Gamma0 92).map_le_range (Matrix.SpecialLinearGroup.mapGL ℝ)
private theorem period : (1:ℝ)∈BSDGamma92Index.level.strictPeriods := by
  change _∈(CongruenceSubgroup.Gamma0 92 : Subgroup (GL (Fin 2) ℝ)).strictPeriods
  simp

/-- The elementary inputs are N², D², ND and the proposed differential F. -/
theorem identity_of_weight_two (a b c f : ModularForm BSDGamma92Index.level 2)
    (ha : qExpansion 1 a=liftSeries N^2) (hb : qExpansion 1 b=liftSeries D^2)
    (hc : qExpansion 1 c=liftSeries N*liftSeries D) (hf : qExpansion 1 f=liftSeries F) :
    Identity := by
  let S := fun t : ModularForm BSDGamma92Index.level 2 ↦ BSDSerreExpansion.form incl t
  let poly := a.mul c - c.mul b + b.mul b
  let lhs := (S c).mul (S c) - (S a).mul (S b)
  let term := (f.mul f).mul poly
  let rhs := (term+term)+(term+term)
  apply BSDLevel92Sturm.identity_of_modular (lhs-rhs)
  have sub {k : ℤ} (u v : ModularForm BSDGamma92Index.level k) :
      qExpansion 1 (u-v : ModularForm _ k)=qExpansion 1 u-qExpansion 1 v :=
    ModularForm.qExpansion_sub one_pos period u v
  have add {k : ℤ} (u v : ModularForm BSDGamma92Index.level k) :
      qExpansion 1 (u+v : ModularForm _ k)=qExpansion 1 u+qExpansion 1 v :=
    ModularForm.qExpansion_add one_pos period u v
  simp only [lhs,rhs,term,poly,S,sub,add,ModularForm.qExpansion_mul one_pos period,
    BSDSerreExpansion.expansion_form incl period,ha,hb,hc,hf]
  change _=liftSeries defect
  simp only [defect,BSDSturmJets.euler,map_sub,map_add,map_pow,map_mul,map_ofNat,
    PowerSeries.map_X,lift_derivative,pow_two,Derivation.leibniz,smul_eq_mul]
  ring

theorem weakBSD_of_weight_two (a b c f : ModularForm BSDGamma92Index.level 2)
    (ha : qExpansion 1 a=liftSeries N^2) (hb : qExpansion 1 b=liftSeries D^2)
    (hc : qExpansion 1 c=liftSeries N*liftSeries D) (hf : qExpansion 1 f=liftSeries F)
    (hecke : BSDLevel92Hecke.Relations)
    (bound : ∀ p : ℕ, p.Prime → 16<p → p≠23 → 2*|BSDOddThetaCoefficients.coefficient p|<(p:ℤ)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankZeroIsogenyClass.short (-1) 1) :=
  BSDLevel92Hecke.weakBSD (identity_of_weight_two a b c f ha hb hc hf) hecke bound

end
end BSDLevel92ThetaForms

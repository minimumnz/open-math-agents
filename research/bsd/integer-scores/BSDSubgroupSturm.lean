import Mathlib

/-! A complex Sturm bound for arithmetic subgroups of SL₂(ℤ) with strict
period one. The product over the other cosets is itself regular at infinity. -/
namespace BSDSubgroupSturm
open UpperHalfPlane SlashInvariantForm Filter Function
open scoped MatrixGroups ModularForm Topology Manifold BigOperators
noncomputable section
variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}

private abbrev Cosets (Γ : Subgroup (GL (Fin 2) ℝ)) := 𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ
private abbrev origin (Γ : Subgroup (GL (Fin 2) ℝ)) : Cosets Γ := ⟦(1:𝒮ℒ)⟧
private noncomputable abbrev others (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] : Finset (Cosets Γ) := by
  classical
  let := Fintype.ofFinite (Cosets Γ)
  exact Finset.univ.erase (origin Γ)

private def residual (sub : Γ≤𝒮ℒ) (f : ModularForm Γ k) :
    SlashInvariantForm Γ (k*(others Γ).card) where
  toFun := ∏ j ∈ others Γ, quotientFunc f j
  slash_action_eq' h hh := by
    classical
    let elem : 𝒮ℒ := ⟨h,sub hh⟩
    let e : Cosets Γ ≃ Cosets Γ := MulAction.toPerm elem⁻¹
    have fix0 : e (origin Γ)=origin Γ := by
      change (⟦elem⁻¹*1⟧ : Cosets Γ)=⟦1⟧
      rw [Quotient.eq,QuotientGroup.leftRel_apply]; simp only [mul_one,inv_inv]; exact hh
    have pres (j : Cosets Γ) : j∈others Γ ↔ e j∈others Γ := by
      simp only [others,Finset.mem_erase,Finset.mem_univ,and_true]
      exact not_congr (show j=origin Γ ↔ e j=origin Γ from e.injective.eq_iff.symm.trans (by rw [fix0]))
    rw [ModularForm.prod_slash,Subgroup.HasDetPlusMinusOne.abs_det (sub hh),one_zpow,one_smul]
    exact Finset.prod_equiv e pres (fun j _ ↦ quotientFunc_smul f (sub hh) j)

private theorem factor (sub : Γ≤𝒮ℒ) (f : ModularForm Γ k) :
    (ModularForm.norm 𝒮ℒ f : ℍ → ℂ)=f*(residual sub f : ℍ → ℂ) := by
  classical
  let := Fintype.ofFinite (Cosets Γ)
  change (∏ j : Cosets Γ, quotientFunc f j)=_*(∏ j ∈ others Γ, quotientFunc f j)
  have e := Finset.mul_prod_erase (Finset.univ : Finset (Cosets Γ)) (quotientFunc f) (Finset.mem_univ (origin Γ))
  simpa [origin,others] using e.symm

private theorem analytic_residual (sub : Γ≤𝒮ℒ) (period : (1:ℝ)∈Γ.strictPeriods) (f : ModularForm Γ k) :
    AnalyticAt ℂ (cuspFunction 1 (residual sub f)) 0 := by
  classical
  have hol (j : Cosets Γ) : MDiff (quotientFunc f j) := by
    induction j using Quotient.inductionOn with
    | h r => exact (ModularForm.translate f r.val⁻¹).holo'
  have bd (j : Cosets Γ) : IsBoundedAtImInfty (quotientFunc f j) := by
    induction j using Quotient.inductionOn with
    | h r =>
      obtain ⟨γ,hγ⟩ := r.property
      change IsBoundedAtImInfty ((f : ℍ → ℂ) ∣[k] r.val⁻¹)
      rw [←hγ,←map_inv]
      have H := ModularFormClass.bdd_at_infty_slash f γ⁻¹
      rw [ModularForm.SL_slash] at H
      convert H using 1
      simp [Matrix.SpecialLinearGroup.mapGL,show algebraMap ℤ ℝ=Int.castRingHom ℝ from Subsingleton.elim ..]
  apply UpperHalfPlane.analyticAt_cuspFunction_zero (by norm_num : (0:ℝ)<1)
    (SlashInvariantFormClass.periodic_comp_ofComplex (residual sub f) period)
  · change MDiff (∏ j ∈ others Γ, quotientFunc f j)
    exact .prod (fun j _ ↦ hol j)
  · change IsBoundedAtImInfty (∏ j ∈ others Γ, quotientFunc f j)
    rw [IsBoundedAtImInfty,BoundedAtFilter]
    rw [show (1:ℍ → ℝ)=(fun x ↦ ∏ j ∈ others Γ, (fun _ : ℍ ↦ (1:ℝ)) x) by ext; simp,Finset.prod_fn]
    exact Asymptotics.IsBigO.finsetProd (fun j _ ↦ bd j)

/-- The norm has at least as many initial zero coefficients as the original form. -/
theorem order_le_norm (sub : Γ≤𝒮ℒ) (period : (1:ℝ)∈Γ.strictPeriods) (f : ModularForm Γ k) :
    (qExpansion 1 f).order ≤ (qExpansion 1 (ModularForm.norm 𝒮ℒ f)).order := by
  rw [factor sub f,qExpansion_mul (ModularFormClass.analyticAt_cuspFunction_zero f (by norm_num) period)
    (analytic_residual sub period f),PowerSeries.order_mul]
  exact le_self_add

theorem sturm_bound (sub : Γ≤𝒮ℒ) (period : (1:ℝ)∈Γ.strictPeriods) (f : ModularForm Γ k)
    (h : ((k*(Γ.relIndex 𝒮ℒ:ℤ)).toNat/12 : ℕ) < (qExpansion 1 f).order) : f=0 := by
  have z := ModularForm.sturm_bound_levelOne (f:=ModularForm.norm 𝒮ℒ f) (lt_of_lt_of_le h (order_le_norm sub period f))
  exact DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff (f:=f) 𝒮ℒ).mp z)

theorem of_coefficients (sub : Γ≤𝒮ℒ) (period : (1:ℝ)∈Γ.strictPeriods) (f : ModularForm Γ k)
    (h : ∀ n ≤ (k*(Γ.relIndex 𝒮ℒ:ℤ)).toNat/12, (qExpansion 1 f).coeff n=0) : f=0 := by
  apply sturm_bound sub period
  let b := (k*(Γ.relIndex 𝒮ℒ:ℤ)).toNat/12
  have H := PowerSeries.nat_le_order (qExpansion 1 f) (b+1) (fun i hi ↦ h i (by omega))
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self b) H

end
end BSDSubgroupSturm

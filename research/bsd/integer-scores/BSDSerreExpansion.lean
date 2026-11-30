import Mathlib

/-! Analytic differentiation in a cusp parameter and the boundedness of the
Serre derivative at every cusp of an arithmetic subgroup of SL₂(ℤ). -/
namespace BSDSerreExpansion
open UpperHalfPlane Function Filter Complex Real Derivative
open scoped Topology Manifold ModularForm MatrixGroups PowerSeries
noncomputable section
local notation "Q" => Function.Periodic.qParam

theorem derivative_at_parameter {h : ℝ} (hh : 0<h) {f : ℍ → ℂ}
    (per : Periodic (f ∘ ofComplex) h) (hol : MDiff f) (bd : IsBoundedAtImInfty f) (z : ℍ) :
    normalizedDerivOfComplex f z=Q h z*deriv (cuspFunction h f) (Q h z)/h := by
  have hq : HasDerivAt (Q h) (Q h z*(2*π*Complex.I/h)) (z:ℂ) := by
    simpa only [id_eq,mul_one] using!
      (((hasDerivAt_id (z:ℂ)).const_mul (2*π*Complex.I)).div_const (h:ℂ)).cexp
  have e : f ∘ ofComplex = cuspFunction h f ∘ Q h :=
    funext (fun w ↦ (Periodic.eq_cuspFunction hh.ne' per w).symm)
  rw [normalizedDerivOfComplex,e,((differentiableAt_cuspFunction hh per hol bd
    (Periodic.norm_qParam_lt_one hh z.im_pos)).hasDerivAt.comp (z:ℂ) hq).deriv]
  have nz := Complex.two_pi_I_ne_zero
  field_simp

theorem derivative_bounded {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (f : ModularForm Γ k) : IsBoundedAtImInfty (normalizedDerivOfComplex f) := by
  let h := Γ.strictWidthInfty
  have hh : 0<h := Γ.strictWidthInfty_pos
  have mem : h∈Γ.strictPeriods := Γ.strictWidthInfty_mem_strictPeriods
  have per := SlashInvariantFormClass.periodic_comp_ofComplex f mem
  have an := ModularFormClass.analyticAt_cuspFunction_zero f hh mem
  have conv : Tendsto (fun z : ℍ ↦ Q h z*deriv (cuspFunction h f) (Q h z)/(h:ℂ)) atImInfty (𝓝 0) := by
    simpa using ((qParam_tendsto_atImInfty hh).mul
      (an.deriv.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hh))).div_const (h:ℂ)
  exact (conv.congr (fun z ↦ (derivative_at_parameter hh per f.holo' (ModularFormClass.bdd_at_infty f) z).symm)).isBigO_one ℝ

/-- Identifying the analytic germ of a given function from its expression in q. -/
theorem cusp_germ {h : ℝ} (hh : 0<h) {f : ℍ → ℂ} {g : ℂ → ℂ}
    (cont : ContinuousAt g 0) (eq : ∀ z : ℍ, f z=g (Q h z)) :
    cuspFunction h f =ᶠ[𝓝 0] g := by
  have ball := Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)
  have away (q : ℂ) (hq : q≠0) (hb : q∈Metric.ball 0 1) : cuspFunction h f q=g q := by
    have im := Periodic.im_invQParam_pos_of_norm_lt_one hh (mem_ball_zero_iff.mp hb) hq
    let z : ℍ := ⟨Periodic.invQParam h q,im⟩
    rw [cuspFunction,Periodic.cuspFunction_eq_of_nonzero _ _ hq,Function.comp_apply,ofComplex_apply_of_im_pos im]
    simpa [z,Periodic.qParam_right_inv hh.ne' hq] using eq z
  have punct : cuspFunction h f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds ball] with q hq hb using away q hq hb
  have at0 : cuspFunction h f 0=g 0 := by
    rw [cuspFunction,Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
    exact ((cont.tendsto.mono_left nhdsWithin_le_nhds).congr' punct.symm).limUnder_eq
  filter_upwards [ball] with q hb
  by_cases hq : q=0
  · simpa only [hq] using at0
  · exact away q hq hb

theorem expansion_derivative {f : ℍ → ℂ} (per : Periodic (f ∘ ofComplex) 1)
    (hol : MDiff f) (bd : IsBoundedAtImInfty f) :
    qExpansion 1 (normalizedDerivOfComplex f) = PowerSeries.X * PowerSeries.derivative ℂ (qExpansion 1 f) := by
  let g := cuspFunction 1 f
  have an : AnalyticAt ℂ g 0 := analyticAt_cuspFunction_zero one_pos per hol bd
  have germ : cuspFunction 1 (normalizedDerivOfComplex f) =ᶠ[𝓝 0] fun q ↦ q*deriv g q := by
    apply cusp_germ one_pos (continuousAt_id.mul an.deriv.continuousAt)
    intro z; change _=Q 1 z*deriv (cuspFunction 1 f) (Q 1 z); simpa only [Complex.ofReal_one,div_one] using derivative_at_parameter one_pos per hol bd z
  ext n
  rw [qExpansion_coeff,germ.iteratedDeriv_eq]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,qExpansion_coeff]
    change _*iteratedDeriv (n+1) (id*deriv g) 0=_
    rw [iteratedDeriv_mul contDiffAt_id an.deriv.contDiffAt]
    rw [Finset.sum_eq_single (1:ℕ)]
    · simp [iteratedDeriv_id,←iteratedDeriv_succ',g]
      ring
    · intro j _ hj; by_cases hz : j=0 <;> simp [iteratedDeriv_id,hz,hj]
    · simp

open Matrix.SpecialLinearGroup ConjAct
open scoped Pointwise

/-- The Serre derivative raises the weight by two on arithmetic subgroups of SL₂(ℤ). -/
def form {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (incl : Γ≤𝒮ℒ)
    {k : ℤ} (f : ModularForm Γ k) : ModularForm Γ (k+2) where
  toFun := serreDerivative k f
  holo' := serreDerivative_mdifferentiable _ f.holo'
  slash_action_eq' g hg := by
    obtain ⟨γ,hγ⟩ := incl hg
    have es : (f : ℍ → ℂ) ∣[k] γ=f := by
      rw [ModularForm.SL_slash]
      convert SlashInvariantFormClass.slash_action_eq f g hg using 2
      simpa [mapGL,show algebraMap ℤ ℝ=Int.castRingHom ℝ from Subsingleton.elim ..] using hγ
    rw [←hγ]
    change (serreDerivative (k:ℂ) f) ∣[k+2] γ=_
    rw [serreDerivative_slash_equivariant (k:=k) (F:=(f : ℍ → ℂ)) (γ:=γ) f.holo',es]
  bdd_at_cusps' {c} hc := by
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z (by rwa [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc)).mpr
    intro γ _
    rw [serreDerivative_slash_equivariant (k:=k) (F:=(f : ℍ → ℂ)) (γ:=γ) f.holo']
    let t := ModularForm.translate f γ
    have : (toConjAct (γ : GL (Fin 2) ℝ)⁻¹ • Γ).IsArithmetic := by
      simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
        using! Subgroup.IsArithmetic.conj Γ (mapGL ℚ γ)⁻¹
    change IsBoundedAtImInfty (serreDerivative (k:ℂ) t)
    have b := (EisensteinSeries.isBoundedAtImInfty_E2.mul (ModularFormClass.bdd_at_infty t)).const_smul_left ((k:ℂ)*12⁻¹)
    have es : serreDerivative (k:ℂ) t = normalizedDerivOfComplex t -
        ((k:ℂ)*12⁻¹) • (EisensteinSeries.E2 * (t : ℍ → ℂ)) := by
      ext z; simp [serreDerivative,Pi.smul_apply,smul_eq_mul,mul_assoc]
    rw [es]
    exact (derivative_bounded t).sub b

private theorem e2_period : Periodic (EisensteinSeries.E2 ∘ ofComplex) (1:ℂ) := by
  intro w
  by_cases hp : 0<w.im
  · have hp' : 0<(w+1).im := by simpa
    simp only [Function.comp_apply,ofComplex_apply_of_im_pos hp',ofComplex_apply_of_im_pos hp,
      EisensteinSeries.E2_eq_tsum_cexp]
    simp [mul_add,Complex.exp_add]
  · have hp' : (w+1).im≤0 := by simpa using le_of_not_gt hp
    simp [ofComplex_apply_of_im_nonpos hp',ofComplex_apply_of_im_nonpos (le_of_not_gt hp)]

/-- Fourier expansion of the bundled Serre derivative for strict period one. -/
theorem expansion_form {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (incl : Γ≤𝒮ℒ) (mem : (1:ℝ)∈Γ.strictPeriods) {k : ℤ} (f : ModularForm Γ k) :
    qExpansion 1 (form incl f) =
      PowerSeries.X * PowerSeries.derivative ℂ (qExpansion 1 f) -
      PowerSeries.C ((k:ℂ)*12⁻¹)*qExpansion 1 EisensteinSeries.E2*qExpansion 1 f := by
  let e := EisensteinSeries.E2
  let d := normalizedDerivOfComplex (f : ℍ → ℂ)
  let c := (k:ℂ)*12⁻¹
  have per := SlashInvariantFormClass.periodic_comp_ofComplex f mem
  have hol := ModularFormClass.holo f
  have bd := ModularFormClass.bdd_at_infty f
  have af := ModularFormClass.analyticAt_cuspFunction_zero f one_pos mem
  have ae : AnalyticAt ℂ (cuspFunction 1 e) 0 :=
    analyticAt_cuspFunction_zero one_pos e2_period E2_mdifferentiable
      EisensteinSeries.isBoundedAtImInfty_E2
  have ad : AnalyticAt ℂ (cuspFunction 1 d) 0 := by
    have eq : cuspFunction 1 d =ᶠ[𝓝 0] fun q ↦ q*deriv (cuspFunction 1 f) q := by
      apply cusp_germ one_pos (continuousAt_id.mul af.deriv.continuousAt)
      intro z; change _=Q 1 z*deriv (cuspFunction 1 f) (Q 1 z)
      simpa only [Complex.ofReal_one,div_one] using derivative_at_parameter one_pos per hol bd z
    exact (analyticAt_id.mul af.deriv).congr eq.symm
  have prod : AnalyticAt ℂ (cuspFunction 1 (e*(f : ℍ → ℂ))) 0 := by
    rw [cuspFunction_mul ae.continuousAt af.continuousAt]; exact ae.mul af
  have term : AnalyticAt ℂ (cuspFunction 1 (c • (e*(f : ℍ → ℂ)))) 0 := by
    rw [cuspFunction_smul prod.continuousAt]; exact prod.const_smul
  have vals : (form incl f : ℍ → ℂ)=d - c • (e*(f : ℍ → ℂ)) := by
    funext z; change _ - c*e z*f z = _ - c*(e z*f z); ring
  rw [vals,qExpansion_sub ad term,qExpansion_smul prod,qExpansion_mul ae af,
    show qExpansion 1 d=_ from expansion_derivative per hol bd]
  rw [PowerSeries.smul_eq_C_mul]
  ring

end
end BSDSerreExpansion

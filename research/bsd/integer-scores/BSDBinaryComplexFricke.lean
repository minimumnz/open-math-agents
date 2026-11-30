import BSDBinaryHolomorphic

/-! The Fricke transformation of a binary theta series on the upper half-plane. -/
namespace BSDBinaryComplexFricke
open UpperHalfPlane BSDBinaryRepresentations BSDBinaryTheta BSDBinaryHolomorphic
open Complex Real Filter Set Function
open scoped Topology Manifold
noncomputable section

/-- Normalize the imaginary-axis variable so Fricke inversion is z ↦ −1/z. -/
def wave (N : ℕ) (F : Form) (z : ℂ) :=
  (scalar F).sum (Periodic.qParam 1 (z/(Real.sqrt N:ℝ)))

private theorem positive {N : ℕ} (hN : 0<N) {z : ℂ} (hz : 0<z.im) :
    0<(z/(Real.sqrt N:ℝ)).im := by
  simpa [div_ofReal_im] using div_pos hz (Real.sqrt_pos.mpr (by exact_mod_cast hN : 0<(N:ℝ)))

theorem differentiable {N : ℕ} (hN : 0<N) (F : Form) {z : ℂ} (hz : 0<z.im) :
    DifferentiableAt ℂ (wave N F) z := by
  have h₁ : DifferentiableAt ℂ (fun z : ℂ ↦ z/(Real.sqrt N:ℝ)) z := differentiableAt_id.div_const _
  have h₂ := (Periodic.differentiable_qParam (h:=1) _).comp z h₁
  exact ((scalar F).analyticOnNhd _ (disk (Periodic.norm_qParam_lt_one one_pos
    (positive hN hz)))).differentiableAt.comp z h₂

theorem imaginary_axis {N : ℕ} (hN : 0<N) (F : Form) (red : Reduced F) {t : ℝ} (ht : 0<t) :
    wave N F ((t:ℂ)*Complex.I)=(series N F t:ℂ) := by
  let z : ℂ := (t:ℂ)*Complex.I/(Real.sqrt N:ℝ)
  have hp : 0<z.im := positive hN (by simpa)
  have E := BSDBinaryHolomorphic.hasSum F ⟨z,hp⟩
  have R := Complex.hasSum_ofReal.mpr (BSDBinaryRepresentations.expansion F red hN ht)
  apply E.unique (R.congr_fun (fun n ↦ ?_))
  simp only [ofReal_mul,ofReal_natCast,ofReal_exp,smul_eq_mul,Periodic.qParam,
    ofReal_one,div_one,←Complex.exp_nat_mul]
  congr 2
  dsimp [z,BSDHalfMomentFrequency.frequency]
  push_cast
  rw [show (2*(π:ℂ)*Complex.I*((t:ℂ)*Complex.I/(Real.sqrt N:ℝ))) =
      -2*π*t/(Real.sqrt N:ℝ) by rw [mul_div_assoc',←mul_assoc]; ring_nf; simp [Complex.I_sq]]
  ring

private theorem axis_unique {f g : ℂ → ℂ}
    (hf : ∀ z : ℂ, 0<z.im → DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, 0<z.im → DifferentiableAt ℂ g z)
    (eq : ∀ (t : ℝ), 0<t → f ((t:ℂ)*Complex.I)=g ((t:ℂ)*Complex.I)) :
    ∀ z : ℂ, 0<z.im → f z=g z := by
  have op : IsOpen {z : ℂ | 0<z.im} := isOpen_lt continuous_const Complex.continuous_im
  have af := DifferentiableOn.analyticOnNhd (fun z hz ↦ (hf z hz).differentiableWithinAt) op
  have ag := DifferentiableOn.analyticOnNhd (fun z hz ↦ (hg z hz).differentiableWithinAt) op
  have shift : Tendsto (fun t : ℝ ↦ (t:ℂ)*Complex.I) (𝓝[≠] 1) (𝓝[≠] Complex.I) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have ct : Continuous (fun t : ℝ ↦ (t:ℂ)*Complex.I) := by fun_prop
      simpa using (ct.tendsto (1:ℝ)).mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (1:ℝ)≤𝓝 1)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro e; apply ht
      exact_mod_cast (mul_right_cancel₀ Complex.I_ne_zero (show (t:ℂ)*Complex.I=1*Complex.I by simpa using e))
  have fr : ∃ᶠ w in 𝓝[≠] Complex.I, f w=g w := by
    apply shift.frequently
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht using eq t ht
  exact fun z hz ↦ af.eqOn_of_preconnected_of_frequently_eq ag
    (convex_halfSpace_im_gt 0).isPreconnected (by change 0<Complex.I.im; simp) fr hz

theorem transform {N : ℕ} (hN : 0<N) (F : Form) (red : Reduced F) {r : ℝ}
    (hr : 0<r) (level : (N:ℝ)=r^2*disc F) {z : ℂ} (hz : 0<z.im) :
    wave N F (-z⁻¹)= -(Complex.I*(r:ℂ)*z)*wave N F ((r:ℂ)^2*z) := by
  apply axis_unique (f:=fun w ↦ wave N F (-w⁻¹))
    (g:=fun w ↦ -(Complex.I*(r:ℂ)*w)*wave N F ((r:ℂ)^2*w)) _ _ _ z hz
  · intro w hw
    have hu : w≠0 := by intro e; simp [e] at hw
    have hi : 0<(-w⁻¹).im := by simpa using (⟨w,hw⟩ : ℍ).im_inv_neg_coe_pos
    have dw : DifferentiableAt ℂ (fun u : ℂ ↦ -u⁻¹) w := by fun_prop (disch := assumption)
    have comp := (differentiable hN F hi).comp w dw
    exact comp
  · intro w hw
    have hi : 0<((r:ℂ)^2*w).im := by
      simp only [←Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      exact mul_pos (sq_pos_of_pos hr) hw
    have dw : DifferentiableAt ℂ (fun u : ℂ ↦ (r:ℂ)^2*u) w := by fun_prop
    have comp := (differentiable hN F hi).comp w dw
    exact (by fun_prop : DifferentiableAt ℂ (fun a : ℂ ↦ -(Complex.I*(r:ℂ)*a)) w).mul comp
  · intro t ht
    rw [show -((t:ℂ)*Complex.I)⁻¹=((1/t:ℝ):ℂ)*Complex.I by simp [mul_inv_rev,mul_comm],
      show (r:ℂ)^2*((t:ℂ)*Complex.I)=((r^2*t:ℝ):ℂ)*Complex.I by push_cast; ring,
      imaginary_axis hN F red (one_div_pos.mpr ht),imaginary_axis hN F red (by positivity),
      BSDBinaryTheta.transform hN F red.1 hr level.symm ht]
    push_cast; ring_nf; simp

end
end BSDBinaryComplexFricke

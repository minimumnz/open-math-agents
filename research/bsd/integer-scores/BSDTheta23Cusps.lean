import BSDTheta23Character

/-! At every rational cusp the two discriminant-23 theta functions are bounded
in weight one. They define holomorphic forms on Γ₁(23). -/
namespace BSDTheta23Cusps
open BSDTheta23Gluing BSDTheta23Rows BSDTheta23Character BSDTheta23Scalar BSDUnaryThetaFourier
open BSDWeilTheta UpperHalfPlane Real Complex ModularForm Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups ModularForm
noncomputable section

private theorem atom_norm (a m : ℝ) (n : ℤ) (z : ℂ) :
    ‖atom (a:ℂ) ((m:ℂ)*z) n‖=Real.exp (-π*((n:ℝ)+a)^2*m*z.im) := by
  rw [atom,Complex.norm_exp]; congr 1
  rw [show (n:ℂ)+(a:ℂ)=(((n:ℝ)+a:ℝ):ℂ) by push_cast; rfl,←Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem unary_bounded (m : ℕ) [NeZero m] (r : ℤ) :
    IsBoundedAtImInfty (fun z : ℍ ↦ BSDUnaryThetaFourier.component m r z) := by
  let a : ℝ := r/m
  let b := fun n : ℤ ↦ Real.exp (-π*((n:ℝ)+a)^2*m)
  have hm : 0<(m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have sm : Summable b := by
    have s := (shifted_hasSum (a:ℂ) ((m:ℂ)*Complex.I) (by simpa using hm)).summable.norm
    have e (n : ℤ) : ‖atom (a:ℂ) ((m:ℂ)*Complex.I) n‖=b n := by
      simpa only [Complex.I_im,mul_one,b,Complex.ofReal_natCast] using atom_norm a (m:ℝ) n Complex.I
    simpa only [e] using s
  apply isBoundedAtImInfty_iff.mpr
  refine ⟨∑' n, b n,1,fun z hz ↦ ?_⟩
  have s := shifted_hasSum (a:ℂ) ((m:ℂ)*(z:ℂ)) (by simpa [Complex.mul_im] using mul_pos hm z.im_pos)
  change ‖shifted ((r:ℂ)/m) (m*(z:ℂ))‖≤_
  rw [show ((r:ℂ)/m)=(a:ℂ) by dsimp [a]; push_cast; rfl,←s.tsum_eq]
  apply le_trans (norm_tsum_le_tsum_norm s.summable.norm)
  apply Summable.tsum_le_tsum _ s.summable.norm sm
  intro n
  have e := atom_norm a (m:ℝ) n (z:ℂ)
  rw [Complex.ofReal_natCast] at e
  rw [e]; apply Real.exp_le_exp.mpr
  change -π*((n:ℝ)+a)^2*m*z.im≤ -π*((n:ℝ)+a)^2*m
  simpa only [mul_one] using mul_le_mul_of_nonpos_left hz
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)) hm.le)


theorem component_bounded (f : Family) (l : Fin 23) :
    IsBoundedAtImInfty (fun z : ℍ ↦ series f l z) := by
  let A := boundedAtImInftySubalgebra ℂ
  change (fun z : ℍ ↦ series f l z)∈A
  rw [show (fun z : ℍ ↦ series f l z)=∑ j : Fin (width f), (fun z : ℍ ↦
        BSDUnaryThetaFourier.component (width f) j.val z*BSDUnaryThetaFourier.component (23*width f) (raw f j l) z) by
    ext z; simp [series,Finset.sum_apply]]
  apply A.sum_mem
  intro j _; exact (unary_bounded (width f) j.val).mul (unary_bounded (23*width f) (raw f j l))

theorem row_bounded (f : Family) (u v : ZMod 23) : IsBoundedAtImInfty (row f u v) := by
  let A := boundedAtImInftySubalgebra ℂ
  change (fun z : ℍ ↦ ∑ x : ZMod 23, vector psi u v x*binary f x z)∈A
  rw [show (fun z : ℍ ↦ ∑ x : ZMod 23, vector psi u v x*binary f x z)=
      ∑ x : ZMod 23, (fun z : ℍ ↦ vector psi u v x*binary f x z) by ext z; simp [Finset.sum_apply]]
  apply A.sum_mem
  intro x _; exact (component_bounded f (indexEquiv x)).const_smul_left (vector psi u v x)

theorem all_slashes (f : Family) (g : SL(2,ℤ)) : IsBoundedAtImInfty (theta f ∣[(1:ℤ)] g) := by
  have h := covariance f g (1,0)
  have c : chi 1=1 := by decide +kernel
  change row f 1 0 ∣[(1:ℤ)] g=_ at h
  rw [at_column_zero,c,Int.cast_one,one_mul,ModularForm.SL_smul_slash] at h
  have b := row_bounded f (column g (1,0)).1 (column g (1,0)).2
  have eq : theta f ∣[(1:ℤ)] g=(gauss psi)⁻¹ • row f (column g (1,0)).1 (column g (1,0)).2 := by
    rw [←h,smul_smul,inv_mul_cancel₀ nonzero_gauss,one_smul]
  rw [eq]; exact b.const_smul_left _

def form (f : Family) : ModularForm (Gamma1 23) 1 where
  toFun := theta f
  holo' := BSDBinaryHolomorphic.holomorphic _
  slash_action_eq' g hg := by
    obtain ⟨γ,hγ,rfl⟩ := hg
    have h := (Gamma1_mem 23 γ).mp hγ
    have e := transform f γ h.2.2
    have c : chi 1=1 := by decide +kernel
    rw [h.2.1,c,Int.cast_one,one_smul] at e
    rw [ModularForm.SL_slash] at e
    simpa [mapGL,show algebraMap ℤ ℝ=Int.castRingHom ℝ from Subsingleton.elim ..] using e
  bdd_at_cusps' {c} hc := by
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z (by rwa [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc)).mpr
    exact fun γ _ ↦ all_slashes f γ

end
end BSDTheta23Cusps

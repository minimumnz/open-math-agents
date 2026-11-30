import BSDLogarithmicOrderBound

/-! Realization of the H1 proposed in Left to Solve repair PR 121256, using its
gluing condition on the half-plane of absolute convergence. -/
namespace BSDCorrectedMellinFamily
open BSDSignedMellinModel BSDRankSampling BSDMellinVariation Complex Set
noncomputable section

def pair {E : WeierstrassCurve.Affine ℚ} {p : ℕ} (M : Model E p) : WeakFEPair ℂ where
  f t := (M.kernel.theta t:ℂ)
  g t := (M.kernel.theta t:ℂ)
  k := 2
  ε := (-1)^p
  f₀ := 0
  g₀ := 0
  hf_int := (continuous_ofReal.comp_continuousOn M.kernel.continuousOn).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuous_ofReal.comp_continuousOn M.kernel.continuousOn).locallyIntegrableOn measurableSet_Ioi
  hk := two_pos
  hε := by simp
  h_feq := fun t ht ↦ by simpa using congrArg ((↑) : ℝ → ℂ) (M.kernel.inversion t ht)
  hf_top := fun r ↦ by simpa using M.kernel.rapid r
  hg_top := fun r ↦ by simpa using M.kernel.rapid r

def level (n : ℕ) := (if n%2=1 then 32 else 16)*n^2

theorem scale_level {n : ℕ} (hn : 0<n) :
    OMARN.leadN_kappa n=2*Real.pi/Real.sqrt (level n) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  unfold OMARN.leadN_kappa level
  split_ifs
  · push_cast
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq hn'.le]
    have h : Real.sqrt 32=2*Real.sqrt 8 := by
      rw [show (32:ℝ)=4*8 by norm_num,Real.sqrt_mul (by norm_num)]; norm_num
    rw [h]; ring
  · push_cast
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq hn'.le]
    norm_num; ring

theorem completion_factor {C : ℕ} (hC : 0<C) (s : ℂ) :
    Complex.Gamma s*((2*Real.pi/Real.sqrt (C:ℝ):ℝ):ℂ)^(-s)=
      Complex.exp (Complex.log (C:ℂ)*(s/2))*(Complex.Gammaℂ s/2) := by
  let a : ℝ := 2*Real.pi
  have ha : 0<a := by dsimp [a]; positivity
  have hc : 0<(C:ℝ) := by exact_mod_cast hC
  have hr : 0<Real.sqrt (C:ℝ) := Real.sqrt_pos.mpr hc
  have hr' : 0<a/Real.sqrt (C:ℝ) := by positivity
  have hlog : Real.log (a/Real.sqrt (C:ℝ))=Real.log a-Real.log C/2 := by
    rw [Real.log_div ha.ne' hr.ne',Real.log_sqrt hc.le]
  have expEq : ((a/Real.sqrt (C:ℝ):ℝ):ℂ)^(-s) =
      Complex.exp (Complex.log (C:ℂ)*(s/2))*(a:ℂ)^(-s) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr'.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),← Complex.exp_add]
    congr 1
    rw [←Complex.ofReal_log hr'.le,←Complex.ofReal_log ha.le]
    rw [show (C:ℂ)=((C:ℝ):ℂ) by simp,←Complex.ofReal_log hc.le,hlog]
    push_cast; ring
  rw [Complex.Gammaℂ_def]
  change Complex.Gamma s*((a/Real.sqrt (C:ℝ):ℝ):ℂ)^(-s)=_
  rw [expEq]
  have haC : (a:ℂ)=2*Real.pi := by dsimp [a]; push_cast; rfl
  rw [haC]; ring

/-- The exact family specialization of the proposed replacement H1. -/
theorem repaired_H1 {n : ℕ} (hs : Squarefree n) :
    ∃ (C : ℕ) (P : WeakFEPair ℂ), C=level n ∧ 0<C ∧ IsStrongFEPair P ∧ P.k=2 ∧
      P.g=P.f ∧ (∀ s : ℂ, 3/2<s.re →
        P.Λ s=(Complex.exp (Complex.log (C:ℂ)*(s/2))*(Complex.Gammaℂ s/2))*
          (congruentCurve n).LSeries s) ∧ ∀ t : ℝ, 0<t → (P.f t).im=0 := by
  obtain ⟨M,hm⟩ := congruent_model hs
  have hn : 0<n := Nat.pos_of_ne_zero hs.ne_zero
  have hl : 0<level n := by unfold level; split_ifs <;> positivity
  have hP : IsStrongFEPair (pair M) := ⟨rfl,rfl⟩
  refine ⟨level n,pair M,rfl,hl,hP,rfl,rfl,?_,fun _ _ ↦ rfl⟩
  intro s hRe
  rw [hP.Λ_eq]
  have he : (fun m ↦ (coefficient (congruentCurve n) m:ℂ))=(↑) ∘ (congruentCurve n).LFunction := by
    funext m; simp [coefficient]
  have h := OMACM8.cm8HE_mellin_theta_eq M.scale_pos (OMACM8.cm8HE_c_zero M.bound) M.bound
    (by linarith : 0<s.re) (he ▸ M.summable s hRe)
  change M.kernel.completed s=_ at h ⊢
  rw [h,hm,scale_level hn,completion_factor hl,he]
  rfl

end
end BSDCorrectedMellinFamily

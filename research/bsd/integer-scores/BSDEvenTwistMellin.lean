import BSDEighthTranslate
import BSDCuspTwist

/-! Entire continuation and the central radial limit for positive-sign even parameters. -/
namespace BSDEvenTwistMellin
noncomputable section
open OMABL OMARN OMACM8 OMATW Complex Filter BSDEighthTranslate
open scoped Topology

def scale (n : ℕ) : ℝ := Real.pi/(4*n)
def theta (n : ℕ) (t : ℝ) := ∑' m : ℕ, coeff n m*Real.exp (-scale n*m*t)
def canonical (n : ℕ) (s : ℂ) := mellin (fun t : ℝ ↦ ((theta n t:ℝ):ℂ)) s*
    (scale n:ℂ)^s*(Complex.Gamma s)⁻¹

theorem bound (n m : ℕ) : |coeff n m|≤3*m := by
  exact leadN_twCoeff_bound 4 n (fun j ↦ by rw [tw4A2_baseCoeff_four]; exact OMACM.abs_cmCoeff_le j) m

theorem FE {n : ℕ} (hsq : Squarefree n) (ho : Odd n) (h4 : n%4=1) (t : ℝ) (ht : 0<t) :
    (∑' m : ℕ, coeff n m*Real.exp (-scale n*m/t))=t^2*theta n t := by
  simpa [coeff,theta,scale,h4] using theta_fe_even n hsq ho ht

theorem central {n : ℕ} (hsq : Squarefree n) (ho : Odd n) (h4 : n%4=1) :
    canonical n 1=(leadB_omega (coeff n) (scale n):ℂ) := by
  have hn : 0<(n:ℝ) := by exact_mod_cast ho.pos
  have hk : 0<scale n := by unfold scale; positivity
  have h := cm8HE_mellin_theta_one hk (bound n) (FE hsq ho h4)
  unfold canonical theta
  rw [Complex.cpow_one,Complex.Gamma_one,inv_one,mul_one,h]
  unfold leadB_omega; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hk.ne']

theorem axis {n : ℕ} (hsq : Squarefree n) (ho : Odd n) (h4 : n%4=1) :
    Tendsto (fun t : ℝ ↦ leadB_F (coeff n) ((t:ℂ)*I)) (𝓝[>] 0) (𝓝 (canonical n 1)) := by
  have hn : 0<(n:ℝ) := by exact_mod_cast ho.pos
  have hk : 0<scale n := by unfold scale; positivity
  rw [central hsq ho h4]
  apply leadB_tendsto_F_axis (N:=64*(n:ℝ)^2) (bound n) hk _ (FE hsq ho h4)
  unfold scale; field_simp; ring

theorem continuation {n : ℕ} (hsq : Squarefree n) (ho : Odd n) (h4 : n%4=1) :
    Differentiable ℂ (canonical n) ∧
    HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve (2*n)) (canonical n) := by
  have hn : 0<(n:ℝ) := by exact_mod_cast ho.pos
  have hk : 0<scale n := by unfold scale; positivity
  have hkc := Complex.ofReal_ne_zero.mpr hk.ne'
  have hd : Differentiable ℂ (canonical n) := ((cm8HE_mellin_theta_entire hk (bound n) (FE hsq ho h4)).1.mul
      (differentiable_id.const_cpow (Or.inl hkc))).mul Complex.differentiable_one_div_Gamma
  refine ⟨hd,fun s ↦ (hd.analyticAt s).meromorphicAt,?_⟩
  intro s hs
  obtain ⟨hsum,_⟩ := exists_entire_twCoeff 4 (by decide) (n:ℤ) (by exact_mod_cast ho.pos.ne')
  have hs0 : 0<s.re := by linarith
  have hpow : (scale n:ℂ)^s≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hkc)
  have hG := Complex.Gamma_ne_zero_of_re_pos hs0
  have H : LSeriesSummable (fun m : ℕ ↦ (coeff n m:ℂ)) s := by
    rw [show (fun m ↦ (coeff n m:ℂ))=fun m ↦ ((twCoeff 4 (n:ℤ) m:ℤ):ℂ) by funext m; simp [coeff]]
    exact hsum s hs
  unfold canonical theta
  rw [cm8HE_mellin_theta_eq hk (cm8HE_c_zero (bound n)) (bound n) hs0 H,Complex.cpow_neg]
  have eqc : (fun m : ℕ ↦ (coeff n m:ℂ))=(↑) ∘ (BSDRankSampling.congruentCurve (2*n)).LFunction := by
    have eqn : ETw 4 (n:ℤ)=BSDRankSampling.congruentCurve (2*n) := by
      unfold ETw BSDRankSampling.congruentCurve; congr 1 <;> push_cast <;> ring
    rw [← eqn]; funext m
    simp [coeff,LFunction_ETw 4 (by decide) (n:ℤ) (Int.squarefree_natCast.mpr hsq) (by exact_mod_cast ho) m]
  rw [eqc]; field_simp; rfl
end
end BSDEvenTwistMellin

import BSDRankTwoDescent
import BSDCentralVanishing

/-! Relating the second derivative of the completed Hasse–Weil series to a single
real integral for the even functional equation. -/

namespace BSDSecondMellin
noncomputable section
open Filter Set MeasureTheory Complex BSDPrimeAbel OMABL
open scoped Topology

def moment (N : ℕ) := ∫ t in Ioi (1:ℝ), theta N t*(Real.log t)^2

private def completed (N : ℕ) := mellin (fun t : ℝ ↦ (theta N t:ℂ))

theorem second {N : ℕ} (hsq : Squarefree N) (ho : Odd N) (hr : N%8=1 ∨ N%8=3) :
    iteratedDeriv 2 (completed N) 1 = ((2*moment N:ℝ):ℂ) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast ho.pos
  have hk : 0<scale N := by unfold scale; positivity
  let F (t : ℝ) : ℂ := (theta N t:ℂ)
  have hb (m : ℕ) : |c N m|≤3*m := leadB_tw_bound N m
  have hc : ContinuousOn F (Ioi 0) := continuous_ofReal.comp_continuousOn (OMACM8.cm8HE_continuousOn_theta hk hb)
  have hs (x : ℝ) (h : 0<x) : theta N (1/x)=x^2*theta N x :=
    OMACM8.cm8HE_theta_fe (even_theta hsq ho hr) h
  let P : WeakFEPair ℂ :=
    { f := F, g := F, k := 2, ε := 1, f₀ := 0, g₀ := 0,
      hf_int := hc.locallyIntegrableOn measurableSet_Ioi, hg_int := hc.locallyIntegrableOn measurableSet_Ioi,
      hk := two_pos, hε := one_ne_zero,
      h_feq := fun x hx ↦ by simpa [F] using congrArg (fun t : ℝ ↦ (t:ℂ)) (hs x hx),
      hf_top := fun r ↦ by simpa [F,theta] using OMACM8.cm8HE_theta_isBigO hk hb r,
      hg_top := fun r ↦ by simpa [F,theta] using OMACM8.cm8HE_theta_isBigO hk hb r }
  have hP : IsStrongFEPair P := ⟨rfl,rfl⟩
  let G (t : ℝ) := Real.log t • F t
  have hg : deriv (mellin F)=mellin G := by
    funext s
    exact (mellin_hasDerivAt_of_isBigO_rpow (a:=s.re+1) (b:=s.re-1) P.hf_int
      (hP.hf_top _) (by linarith) (hP.hf_zero _) (by linarith)).2.deriv
  have hgc : ContinuousOn G (Ioi 0) :=
    (Real.continuousOn_log.mono fun x hx ↦ (ne_of_gt hx)).smul hc
  have hgg := mellin_hasDerivAt_of_isBigO_rpow (a:=2) (b:=0) (s:=(1:ℂ))
    (hgc.locallyIntegrableOn measurableSet_Ioi)
    (isBigO_rpow_top_log_smul (a:=3) (by norm_num) (hP.hf_top _)) (by simp)
    (isBigO_rpow_zero_log_smul (a:= -1) (by norm_num) (hP.hf_zero _)) (by simp)
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  change deriv (deriv (mellin F)) 1=_
  rw [hg,hgg.2.deriv]
  have hfun : (fun t : ℝ ↦ (t:ℂ)^((1:ℂ)-1) • (Real.log t • G t))=
      fun t : ℝ ↦ ((theta N t*(Real.log t)^2:ℝ):ℂ) := by
    funext t; simp [F,G,Complex.real_smul]; ring
  have hi := hgg.1
  unfold MellinConvergent at hi
  rw [hfun] at hi
  have hint : IntegrableOn (fun t : ℝ ↦ theta N t*(Real.log t)^2) (Ioi 0) := by
    simpa only [IntegrableOn,RCLike.re_to_complex,Complex.ofReal_re] using hi.re
  unfold mellin; rw [hfun,integral_complex_ofReal]
  congr 1
  apply OMACM2.cm2H_integral_Ioi_eq_two_mul hint
  intro x hx; rw [hs x hx,one_div,Real.log_inv]; ring

theorem weakBSD_of_moment {N : ℕ} (hN : N=41 ∨ N=65) (h : moment N≠0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankSampling.congruentCurve N) := by
  obtain ⟨h0,hd,hL,hk⟩ := BSDCentralVanishing.central_vanishing hN
  obtain ⟨k,hk2,_,horder⟩ := hk _ hL
  have hsq : Squarefree N := by rcases hN with rfl|rfl <;> decide +kernel
  have ho : Odd N := by rcases hN with rfl|rfl <;> decide
  have hr : N%8=1 ∨ N%8=3 := by rcases hN with rfl|rfl <;> decide
  have hn : 0<(N:ℝ) := by exact_mod_cast ho.pos
  have hκ : 0<scale N := by unfold scale; positivity
  have hb (m : ℕ) : |c N m|≤3*m := leadB_tw_bound N m
  have hC : AnalyticAt ℂ (completed N) 1 :=
    (OMACM8.cm8HE_mellin_theta_entire hκ hb (even_theta hsq ho hr)).1.analyticAt 1
  let g (s : ℂ) := (scale N:ℂ)^s*(Complex.Gamma s)⁻¹
  have hg : AnalyticAt ℂ g 1 := ((differentiable_id.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr hκ.ne'))).mul Complex.differentiable_one_div_Gamma).analyticAt 1
  have hg0 : g 1≠0 := by simpa [g] using Complex.ofReal_ne_zero.mpr hκ.ne'
  have heq : canonical N=completed N*g := by funext s; simp [canonical,completed,g,mul_assoc]
  have orig := horder
  rw [heq,meromorphicOrderAt_mul hC.meromorphicAt hg.meromorphicAt,
    hg.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hg0,add_zero,hC.meromorphicOrderAt_eq] at horder
  have hkA : analyticOrderAt (completed N) 1=k := by
    generalize he : analyticOrderAt (completed N) 1 = e at horder ⊢
    cases e using ENat.recTopCoe with
    | top => simp at horder
    | coe n => simpa using horder
  have hk' : k=2 := by
    by_contra hn'
    have ht : (3:ℕ)≤analyticOrderAt (completed N) 1 := by rw [hkA]; exact_mod_cast (by omega : 3≤k)
    have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hC).mp ht 2 (by decide)
    rw [second hsq ho hr] at hz
    have hzero := Complex.ofReal_eq_zero.mp hz
    exact h (by linarith)
  refine ⟨canonical N,hL,?_⟩
  rw [orig,hk']
  rcases hN with rfl|rfl <;> simp [BSDRankTwoDescent.rank_41,BSDRankTwoDescent.rank_65]

end
end BSDSecondMellin

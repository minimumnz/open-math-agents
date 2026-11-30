import BSDMellinDisk
import Mathlib.Analysis.Complex.PhragmenLindelof

/-! A right-hand-line bound controls the whole central disk for a strong,
self-dual Mellin pair. -/
namespace BSDStrongStripBound
open Complex Set MeasureTheory Filter Asymptotics
open scoped Topology
noncomputable section

private theorem normMellin_integrable (P : WeakFEPair ℂ) (hP : IsStrongFEPair P) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t^(x-1)*‖P.f t‖) (Ioi 0) := by
  have h := mellinConvergent_of_isBigO_rpow (s:=(x:ℂ)) (a:=x+1) (b:=x-1) P.hf_int
    (hP.hf_top _) (by simp) (hP.hf_zero _) (by simp)
  apply h.norm.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  simp only [norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos (show 0<t from ht),
    Complex.sub_re,Complex.ofReal_re,Complex.one_re]

private theorem bounded (P : WeakFEPair ℂ) (hP : IsStrongFEPair P) :
    ∃ C : ℝ, ∀ z : ℂ, -7≤z.re → z.re≤9 → ‖P.Λ z‖≤C := by
  let w (t : ℝ) := t^(8:ℝ)*‖P.f t‖+t^(-8:ℝ)*‖P.f t‖
  have hi : IntegrableOn w (Ioi 0) := by
    have h := (normMellin_integrable P hP 9).add (normMellin_integrable P hP (-7))
    norm_num only [show (9:ℝ)-1=8 by norm_num,show (-7:ℝ)-1= -8 by norm_num] at h
    exact h
  refine ⟨∫ t in Ioi (0:ℝ), w t,?_⟩
  intro z hl hu
  rw [hP.Λ_eq]
  apply norm_integral_le_of_norm_le hi
  rw [ae_restrict_iff' measurableSet_Ioi]
  apply ae_of_all
  intro t ht
  have ht0 : 0<t := ht
  rw [norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos ht0,Complex.sub_re,Complex.one_re]
  by_cases ht1 : 1≤t
  · apply le_trans _ (le_add_of_nonneg_right (by positivity) : t^(8:ℝ)*‖P.f t‖≤w t)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  · apply le_trans _ (le_add_of_nonneg_left (by positivity) : t^(-8:ℝ)*‖P.f t‖≤w t)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_ge ht0 (le_of_not_ge ht1) (by linarith)

theorem reflection (P : WeakFEPair ℂ) (hP : IsStrongFEPair P) (hk : P.k=2) (hg : P.g=P.f) :
    ∀ s : ℂ, P.Λ (2-s)=P.ε*P.Λ s := by
  intro s
  have h := P.functional_equation s
  rw [hP.symm_Λ_eq,hg,←hP.Λ_eq] at h
  simpa [hk] using h

theorem disk_of_right_line (P : WeakFEPair ℂ) (hP : IsStrongFEPair P) (hk : P.k=2)
    (hg : P.g=P.f) (hn : P.Λ 5≠0) {A : ℝ} (hA : ∀ s : ℂ, s.re=9 → ‖P.Λ s‖≤A)
    (z : ℂ) (hz : ‖z-1‖≤8) : ‖P.Λ z‖≤A := by
  have hr := reflection P hP hk hg
  have h5 := hr (2-5)
  rw [show (2:ℂ)-(2-5)=5 by ring,hr 5] at h5
  have hn5 := congrArg norm h5
  simp only [norm_mul] at hn5
  have hε : ‖P.ε‖=1 := by
    have hh : ‖P.ε‖^2=1 := by
      apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hn)
      rw [one_mul]; nlinarith only [hn5]
    nlinarith [norm_nonneg P.ε]
  have hl (s : ℂ) (hs : s.re= -7) : ‖P.Λ s‖≤A := by
    rw [←show (2:ℂ)-(2-s)=s by ring,hr,norm_mul,hε,one_mul]
    exact hA _ (by norm_num [hs])
  obtain ⟨C,hC⟩ := bounded P hP
  have hzr := (abs_le.mp ((Complex.abs_re_le_norm (z-1)).trans hz))
  simp only [Complex.sub_re,Complex.one_re] at hzr
  apply PhragmenLindelof.vertical_strip (a:= -7) (b:=9) hP.differentiable_Λ.diffContOnCl _ hl hA
    (by linarith) (by linarith)
  refine ⟨0,by positivity,0,?_⟩
  simp only [zero_mul,Real.exp_zero]
  apply Asymptotics.IsBigO.of_bound C
  have hm : ∀ᶠ s : ℂ in (comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo (-7) 9)),
      s∈Complex.re ⁻¹' Ioo (-7) 9 := Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr (fun _ h ↦ h))
  filter_upwards [hm] with s hs
  simpa using hC s hs.1.le hs.2.le

end
end BSDStrongStripBound

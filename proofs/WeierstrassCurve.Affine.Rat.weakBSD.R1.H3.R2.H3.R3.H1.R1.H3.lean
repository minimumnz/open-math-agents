import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H1_R1

/-!
Match the Dirichlet series on the Mellin convergence region, then apply the
analytic identity theorem on the elliptic series' convergence half-plane.

Credit: @minimumnz
-/

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H1_R1.H3 := by
  intro E _ N _ f hcoeff hsum s hs
  let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  let a : ℕ → ℂ := fun n ↦ E.LFunction n
  have habscissa : LSeries.abscissaOfAbsConv a ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx ↦
      hsum (x : ℂ) (by simpa using hx)
  let D := {z : ℂ | (3 / 2 : ℝ) < z.re}
  have hanalytic : AnalyticOnNhd ℂ E.LSeries D := by
    intro z hz
    change (3 / 2 : ℝ) < z.re at hz
    change AnalyticAt ℂ (LSeries a) z
    exact LSeries_analyticOnNhd a z (habscissa.trans_lt (by exact_mod_cast hz))
  have hfar (z : ℂ) (hz : 2 < z.re) : L z = E.LSeries z := by
    have hMellin := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := z) (by
      norm_num
      exact hz)
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at hMellin
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at hMellin
    have hz0 : z ≠ 0 := by
      rintro rfl
      norm_num at hz
    change ModularForm.L (two_pos : (0 : ℤ) < 2) f z = LSeries a z
    rw [← hMellin.tsum_eq]
    apply tsum_congr
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hz0]
    · rw [LSeries.term_of_ne_zero hn.ne', hcoeff n hn]
  have hagree : L =ᶠ[𝓝 (3 : ℂ)] E.LSeries := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with z hz using hfar z hz
  have hL : AnalyticOnNhd ℂ L D := fun z _ ↦ (CuspForm.differentiable_L _ _).analyticAt z
  exact hL.eqOn_of_preconnected_of_eventuallyEq hanalytic
    (convex_halfSpace_re_gt _).isPreconnected
    (show (3 : ℂ) ∈ D by norm_num [D]) hagree hs


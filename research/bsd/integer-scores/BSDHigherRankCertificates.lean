import BSDHigherRankMoments
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H1_R1
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1

/-! The shared higher-rank character and height-box requirements, with their
exact thresholds for two congruent-number curves. -/
namespace BSDHigherRankCertificates
open WeierstrassCurve.Affine BSDRankSampling
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H1_R1
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H2_R1

def Characters (E : WeierstrassCurve.Affine ℚ) (r : ℕ) : Prop :=
  ∃ v : Fin r → E.Point, ∀ i : Fin r, ∃ χ : E.Point →+ ZMod 2,
    (∀ (P : E.Point) (k : ℤ), k ≠ 0 → k • P = 0 → χ P = 0) ∧
    ∀ j, χ (v j) = if j = i then 1 else 0

def HeightBoxes (E : WeierstrassCurve.Affine ℚ) (r : ℕ) : Prop :=
  ∀ C : ℝ, 0<C → ∃ B : ℕ, 0<B ∧ ∀ S : Finset E.Point,
    (∀ P∈S, Height.logHeight P.xRep ≤ C*(B:ℝ)^2) → S.card<B^(r+1)

private theorem fg (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] : Module.Finite ℤ E.Point := by
  let : AddGroup.FG E.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  exact Module.Finite.iff_addGroup_fg.mpr inferInstance

theorem characters_iff (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (r : ℕ) :
    Characters E r ↔ r≤Module.finrank ℤ E.Point := by
  let := fg E
  refine ⟨?_,characters_of_finite_and_rank_le⟩
  rintro ⟨v,hv⟩
  simpa using (independent_of_characters v hv).fintype_card_le_finrank

theorem boxes_iff (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (r : ℕ) :
    HeightBoxes E r ↔ Module.finrank ℤ E.Point≤r := by
  let := fg E
  constructor
  · intro hh
    by_contra! hl
    have hn : ((r+1:ℕ):Cardinal)≤Module.rank ℤ E.Point := by
      rw [← Module.finrank_eq_rank]; exact_mod_cast (show r+1≤Module.finrank ℤ E.Point by omega)
    obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_rank hn
    obtain ⟨c,hc⟩ := WeierstrassCurve.Affine.approx_parallelogram_law E
    simp only [WeierstrassCurve.Affine.Point.mwHeight_eq_logHeight] at hc
    let h (P : E.Point) := Height.logHeight P.xRep
    have par (P Q : E.Point) : h (P+Q)+h (P-Q) ≤ 2*(h P+h Q)+c := by
      have e := (abs_le.mp (hc P Q)).2
      dsimp [h]; linarith
    obtain ⟨C,hC,box⟩ := independent_boxes h par v hv (fun P ↦ Height.logHeight_nonneg P.xRep)
    obtain ⟨B,hB,bound⟩ := hh C hC
    obtain ⟨S,hs,hS⟩ := box B hB
    exact (bound S hS).ne hs
  · intro hr
    have hi : ¬ ∃ v : Fin (r+1) → E.Point, LinearIndependent ℤ v := by
      rintro ⟨v,hv⟩
      have h : r+1≤Module.finrank ℤ E.Point := by simpa using hv.fintype_card_le_finrank
      omega
    obtain ⟨p,hp,R,hR,hcard⟩ := cover_of_not_indep E hi
    exact descent_growth E hp R hR hcard

theorem at1254 (r : ℕ) :
    (Characters (congruentCurve 1254) r ↔ r≤3) ∧ (HeightBoxes (congruentCurve 1254) r ↔ 3≤r) := by
  rw [characters_iff,boxes_iff,BSDHigherRankDescent.rank_1254]; simp

theorem at29274 (r : ℕ) :
    (Characters (congruentCurve 29274) r ↔ r≤4) ∧ (HeightBoxes (congruentCurve 29274) r ↔ 4≤r) := by
  rw [characters_iff,boxes_iff,BSDHigherRankDescent.rank_29274]; simp

/-- R3.H4.R1.H2, specialized only in E. The height estimate holds at every
analytic order covered by the board hypothesis. -/
theorem H2_1254 (L : ℂ → ℂ) (r : ℕ)
    (hL : HasseWeil.HasMeromorphicContinuation (congruentCurve 1254) L)
    (hr : 2≤r) (ho : meromorphicOrderAt L 1=r) : HeightBoxes (congruentCurve 1254) r := by
  obtain ⟨k,hk,⟨i,hi⟩,_⟩ := BSDHigherRankMoments.order_1254 L hL
  have : r=k := by exact_mod_cast ho.symm.trans hk
  exact (at1254 r).2.mpr (by omega)

/-- On the rank-four curve the height-box requirement fails precisely at
analytic order two, the first remaining even candidate. -/
theorem H2_29274 (L : ℂ → ℂ) (r : ℕ)
    (hL : HasseWeil.HasMeromorphicContinuation (congruentCurve 29274) L)
    (ho : meromorphicOrderAt L 1=r) : HeightBoxes (congruentCurve 29274) r ↔ r≠2 := by
  obtain ⟨k,hk,⟨i,hi⟩,h2,_⟩ := BSDHigherRankMoments.order_29274 L hL
  have : r=k := by exact_mod_cast ho.symm.trans hk
  rw [(at29274 r).2]; omega

/-- On the rank-four curve the literal height-box requirement at the analytic
order is equivalent to vanishing of just the quadratic logarithmic moment. -/
theorem boxes_29274_iff_integral (L : ℂ → ℂ) (r : ℕ)
    (hL : HasseWeil.HasMeromorphicContinuation (congruentCurve 29274) L)
    (ho : meromorphicOrderAt L 1=r) :
    HeightBoxes (congruentCurve 29274) r ↔ BSDHigherRankMoments.integral 29274 2=0 := by
  rw [H2_29274 L r hL ho]
  have H := BSDHigherRankMoments.order_two_iff (N:=29274) (by decide +kernel) (by decide)
    (by rw [BSDHigherRankDescent.rank_29274]; decide) L hL
  rw [ho] at H
  have he : r=2 ↔ BSDHigherRankMoments.integral 29274 2≠0 := by
    constructor
    · rintro rfl; exact H.mp rfl
    · intro h; exact_mod_cast H.mpr h
  exact (not_congr he).trans not_not

end BSDHigherRankCertificates

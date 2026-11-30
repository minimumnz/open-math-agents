import BSDTunnellTriangle
import OddCWT_R1_H2_R1_H2_R1_H2
import CW_T_R1_H2

/-! The squarefree triangle hypothesis of the shared weak BSD reduction. -/
namespace BSDTunnellConclusion

theorem arithmetic : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H2 :=
  BSDTunnellTriangle.of_traces VerifiedCW.CW_T_R1_H2 VerifiedCW.OddCWT_R1_H2_R1_H2_R1_H2

theorem analytic_rank_zero_excludes_triangles :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2.H2 :=
  OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.main
    BSDCentralReductionCertificate.analytic arithmetic

theorem weakBSD_of_analytic_rank_zero {n : ℕ} (hs : Squarefree n) (L : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve n) L)
    (h0 : meromorphicOrderAt L 1 = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankSampling.congruentCurve n) :=
  BSDTriangleSymbol.test_iff_rank_zero_weakBSD.mp
    (BSDTriangleSymbol.arithmetic_iff_test.mp arithmetic) n hs
    ((BSDCentralValueAlgorithm.correct_order hs L hL).mpr h0)

end BSDTunnellConclusion

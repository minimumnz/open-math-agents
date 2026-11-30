import BSDRankFourMellin
import BSDCongruentPartnerOrders

/-! The analytic orders and the quadratic-moment criterion transfer to the three rational two-isogeny partners. -/
namespace BSDRankFourPartners
open WeierstrassCurve WeierstrassCurve.Affine BSDRankSampling BSDTwoIsogenyMap
open BSDRankZeroIsogenyClass BSDRankFourMellin

abbrev C := congruentCurve 29274

theorem of_same_rank_and_orders (E : Affine ℚ) (h : rankAndOrders E=rankAndOrders C) :
    Module.finrank ℤ E.Point=4 ∧
    (∀ L, HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1=2 ∨ meromorphicOrderAt L 1=4) ∧
    (NumberField.WeakBSD E ↔ BSDHigherRankMoments.integral 29274 2=0) := by
  refine ⟨(congrArg Prod.fst h).trans BSDHigherRankDescent.rank_29274,?_,
    (weakBSD_iff_of_rankAndOrders h).trans BSDRankFourMellin.weakBSD_iff⟩
  intro L hL
  have hm : meromorphicOrderAt L 1∈(rankAndOrders E).2 := ⟨L,hL,rfl⟩
  rw [h] at hm
  obtain ⟨F,hF,he⟩ := hm
  rw [←he]; exact order_two_or_four F hF

theorem partner_models (E : Affine ℚ)
    (hE : E=C ∨ E=M 0 (4*(29274:ℚ)^2) ∨ E=M (-6*29274) ((29274:ℚ)^2) ∨ E=M (6*29274) ((29274:ℚ)^2))
    (D : VariableChange ℚ) :
    Module.finrank ℤ (D • E).Point=4 ∧
    (∀ L, HasseWeil.HasMeromorphicContinuation (D • E) L → meromorphicOrderAt L 1=2 ∨ meromorphicOrderAt L 1=4) ∧
    (NumberField.WeakBSD (D • E) ↔ BSDHigherRankMoments.integral 29274 2=0) :=
  of_same_rank_and_orders _ (BSDCongruentPartnerOrders.models (n:=29274) (by decide +kernel) E (by simpa using hE) D)

end BSDRankFourPartners

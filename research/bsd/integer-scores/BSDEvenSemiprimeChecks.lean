import BSDCentralValueAlgorithm
import BSDDescentFamilies

/-! Weak BSD on three even, squarefree twists. The algebraic ranks use @rorcores's
Genocchi descent (team note #631436). The nonvanishing certificates use the finite
central-value calculation (team note #632103). -/
namespace BSDEvenSemiprimeChecks
open BSDRankSampling BSDCentralValueAlgorithm WeierstrassCurve.Affine

private theorem curve_eq (p q : ℕ) : congruentCurve (2*p*q) =
    (⟨0,0,0,-(2*(p:ℚ)*q)^2,0⟩ : WeierstrassCurve.Affine ℚ) := by
  unfold congruentCurve; push_cast; rfl

theorem of_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hc : (p%8=3 ∧ q%8=3) ∨ (p%8=5 ∧ q%8=5))
    (hs : Squarefree (2*p*q)) (ha : orderZero (2*p*q) = true) :
    NumberField.WeakBSD (congruentCurve (2*p*q)) := by
  apply (weakBSD_of_rank_zero hs ?_).mpr ha
  rw [curve_eq]
  rcases hc with h | h
  · exact OMARS.leadS_finrank_two_pq_three_three hp hq h.1 h.2 hne
  · exact OMARS.leadS_finrank_two_pq hp hq h.1 h.2 hne

set_option maxRecDepth 100000 in
theorem at114 : NumberField.WeakBSD (congruentCurve 114) :=
  of_primes (p:=3) (q:=19) (by decide) (by decide) (by decide) (Or.inl ⟨rfl,rfl⟩)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem at130 : NumberField.WeakBSD (congruentCurve 130) :=
  of_primes (p:=5) (q:=13) (by decide) (by decide) (by decide) (Or.inr ⟨rfl,rfl⟩)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem at418 : NumberField.WeakBSD (congruentCurve 418) :=
  of_primes (p:=11) (q:=19) (by decide) (by decide) (by decide) (Or.inl ⟨rfl,rfl⟩)
    (by decide +kernel) (by decide +kernel)

end BSDEvenSemiprimeChecks

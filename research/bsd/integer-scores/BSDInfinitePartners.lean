import BSDPrimeFamilyExtension
import BSDMarkedPartners

/-! The four curves reached from the prime-twist theorem by marking its three
rational points of order two. The infinite-family input is due to rorcores. -/
open WeierstrassCurve.Affine BSDRankSampling BSDTwoIsogenyMap

namespace BSDInfinitePartners

theorem four_models {p : ℕ} (hp : p.Prime) (hr : p%8=3) :
    NumberField.WeakBSD (congruentCurve p) ∧
    NumberField.WeakBSD (M 0 (4*(p:ℚ)^2)) ∧
    NumberField.WeakBSD (M (-6*(p:ℚ)) ((p:ℚ)^2)) ∧
    NumberField.WeakBSD (M (6*(p:ℚ)) ((p:ℚ)^2)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h : NumberField.WeakBSD (congruentCurve p) := by
    simpa [congruentCurve] using OMAINF.weakBSD_congruent hp hr
  exact ⟨h,(BSDMarkedPartners.congruent_partners p).mp h⟩

theorem infinite_parameters :
    {p : ℕ | p.Prime ∧ p%8=3 ∧
      NumberField.WeakBSD (M (-6*(p:ℚ)) ((p:ℚ)^2)) ∧
      NumberField.WeakBSD (M (6*(p:ℚ)) ((p:ℚ)^2))}.Infinite :=
  OMAINF.infinite_primes_three_mod_eight.mono fun _ hp ↦ ⟨hp.1,hp.2,(four_models hp.1 hp.2).2.2⟩

end BSDInfinitePartners

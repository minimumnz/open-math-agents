import BSDFermatOddRanks
import BSDFermatOddMoments
import BSDMordellCompanions

/-! Weak BSD at rank one for four rational curves obtained from the twists by −11 and 17. -/
namespace BSDFermatOddBSD
open BSDMordellScaling BSDMordellCompanions BSDFermatTwistParity

private theorem certify {D : ℤ} {b : ℚ} (e : E D=curve b) (hb : b≠0)
    (hr : Module.finrank ℤ (curve b).toAffine.Point=1)
    (analytic : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ HasseWeil.HasMeromorphicContinuation (E D) L ∧ meromorphicOrderAt L 1=1) :
    AtRank b 1 ∧ AtRank (-27*b) 1 := by
  obtain ⟨L,_,hL,ho⟩ := analytic
  rw [e] at hL
  have H : AtRank b 1 := ⟨hr,⟨L,hL,by rw [hr]; exact ho⟩,fun F hF ↦ by simpa using (meromorphicOrderAt_congr (hF.unique hL 1)).trans ho⟩
  exact ⟨H,partner_atRank hb H.2.1 hr⟩

theorem twist17 : AtRank 78608 1 ∧ AtRank (-2122416) 1 := by
  convert certify (D:=17) (b:=78608) (by norm_num [E]) (by norm_num) BSDFermatOddRanks.rank17 BSDFermatOddMoments.simple17 using 1; norm_num

theorem twist_neg11 : AtRank (-21296) 1 ∧ AtRank 574992 1 := by
  convert certify (D:=-11) (b:=-21296) (by norm_num [E]) (by norm_num) BSDFermatOddRanks.rank_neg11 BSDFermatOddMoments.simple_neg11 using 1; norm_num

end BSDFermatOddBSD

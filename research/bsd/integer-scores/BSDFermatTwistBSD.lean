import BSDFermatTwistRanks
import BSDFermatTwistFive
import BSDMordellCompanions

/-! Weak BSD at rank one for the twist by five and its three-isogenous partner. -/
namespace BSDFermatTwistBSD
open BSDMordellScaling BSDMordellCompanions

theorem twist_five : AtRank 2000 1 := by
  have hr := BSDFermatTwistRanks.rank_one
  obtain ⟨L,_,hL,ho⟩ := BSDFermatTwistFive.simple_zero
  have he : BSDFermatTwistParity.E 5=curve (2000:ℚ) := by norm_num [BSDFermatTwistParity.E]
  rw [he] at hL
  refine ⟨hr,⟨L,hL,by rw [hr]; exact ho⟩,?_⟩
  intro F hF
  exact (meromorphicOrderAt_congr (hF.unique hL 1)).trans ho

theorem partner : AtRank (-54000) 1 := by
  convert partner_atRank (b:=(2000:ℚ)) (by norm_num) twist_five.2.1 twist_five.1 using 1 <;> norm_num

end BSDFermatTwistBSD

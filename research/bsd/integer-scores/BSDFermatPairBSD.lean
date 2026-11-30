import BSDFermatPairRanks
import BSDFermatSecondOrderTest

/-! Weak BSD at rank two for the Fermat twists by 85 and 109 and their rational three-isogenous partners. -/
namespace BSDFermatPairBSD
open BSDFermatCentralTest BSDFermatTwistParity BSDFermatTwistCoefficients
open BSDFermatSecondOrderTest BSDMordellScaling BSDMordellCompanions

private theorem certify {D : ℤ} {b : ℚ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (h3 : D.natAbs%3=1) (hb : E D=curve b) (hr : Module.finrank ℤ (curve b).toAffine.Point=2)
    (hz : score D.natAbs=0) (hn : 0<second D.natAbs) : AtRank b 2 := by
  refine ⟨hr,?_,?_⟩
  · rw [←hb]
    exact (weakBSD_rank_two_iff hD hs ha h3 (hb ▸ hr)).mpr ⟨hz,hn.ne'⟩
  · intro L hL; rw [←hb] at hL
    simpa using (order_two_iff hD hs ha h3 hL).mpr ⟨hz,hn.ne'⟩

private theorem away85 : Away 85 := by
  intro p hp h
  rcases hp.dvd_mul.mp (show p∣5*17 from h) with h|h
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp h; omega

theorem twist85 : AtRank 9826000 2 := by
  apply certify (D:=85) (by decide) ((Nat.squarefree_iff_nodup_primeFactorsList (by decide)).mpr (by decide +kernel))
    away85 (by decide) (by norm_num [E]) BSDFermatPairRanks.rank85
    BSDFermatCentralExamples.values.2.2.2.1
  exact BSDFermatTwoMoments.positive_85

theorem partner85 : AtRank (-265302000) 2 := by
  convert partner_atRank (b:=(9826000:ℚ)) (by norm_num) twist85.2.1 twist85.1 using 1
  norm_num

theorem twist109 : AtRank 20720464 2 := by
  have hp : Nat.Prime 109 := by decide
  apply certify (D:=109) (by decide) hp.squarefree (BSDMordellPrior.OMAF36.leadF2_prime_factors hp (by decide))
    (by decide) (by norm_num [E]) BSDFermatPairRanks.rank109 BSDFermatCentralExamples.values.2.2.2.2.2
  exact BSDFermatTwoMoments.positive_109

theorem partner109 : AtRank (-559452528) 2 := by
  convert partner_atRank (b:=(20720464:ℚ)) (by norm_num) twist109.2.1 twist109.1 using 1
  norm_num

end BSDFermatPairBSD

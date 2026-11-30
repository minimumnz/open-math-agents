import BSDMordellRankAndOrders
import BSDMordellPrior

/-! Applications to the rank-zero families, prime tables and rank-two
Mordell curves proved by @rorcores in the pinned weak BSD library. -/
namespace BSDMordellCompanions
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellRankAndOrders
open BSDMordellPrior

/-- The rational rank, existence of a continuation, and the central order of
every continuation. -/
def AtRank (b : ℚ) (r : ℕ) : Prop :=
  Module.finrank ℤ (curve b).toAffine.Point=r ∧ NumberField.WeakBSD (curve b) ∧
  ∀ L, HasseWeil.HasMeromorphicContinuation (curve b) L → meromorphicOrderAt L 1=r

theorem partner_atRank {b : ℚ} {r : ℕ} (hb : b≠0) (hs : NumberField.WeakBSD (curve b))
    (hr : Module.finrank ℤ (curve b).toAffine.Point=r) : AtRank (-27*b) r := by
  have H := (weakBSD_partner b hb).mp hs
  have R := (BSDMordellThreeIsogeny.rank_eq b hb).symm.trans hr
  refine ⟨R,H,?_⟩
  obtain ⟨F,hF,horder⟩ := H
  intro L hL
  rw [meromorphicOrderAt_congr (hL.unique hF 1),horder,R]

theorem signed_squarefree {d : ℕ} (hd : Squarefree d) (h12 : ∀ p : ℕ, p.Prime → p ∣ d → p%12=5) :
    AtRank (-27*(d:ℚ)^3) 0 ∧ AtRank (27*(d:ℚ)^3) 0 := by
  have hn : (d:ℚ)≠0 := by exact_mod_cast hd.ne_zero
  have Hpos : NumberField.WeakBSD (curve ((d:ℚ)^3)) := by
    simpa [curve] using OMAJ0S.weakBSD_cube_sq hd h12
  have Hneg : NumberField.WeakBSD (curve (-(d:ℚ)^3)) := by
    simpa [curve] using OMAJ0S.weakBSD_neg_cube_sq hd h12
  constructor
  · apply partner_atRank (pow_ne_zero _ hn) Hpos
    rw [show (d:ℚ)^3=(((d:ℤ)^3:ℤ):ℚ) by norm_num]
    exact OMAJ0S.finrank_cube_sq hd h12
  · rw [show 27*(d:ℚ)^3= -27*(-(d:ℚ)^3) by ring]
    apply partner_atRank (neg_ne_zero.mpr (pow_ne_zero _ hn)) Hneg
    rw [show -(d:ℚ)^3=((-(d:ℤ)^3:ℤ):ℚ) by norm_num]
    exact OMAJ0S.finrank_neg_cube_sq hd h12

theorem prime_tables (p : ℕ) (hp : p.Prime) (h5 : 5≤p) :
    (p≤113 → p≠61 → NumberField.WeakBSD (curve (-27*(p:ℚ)^3))) ∧
    (p≤157 → p≠37 → NumberField.WeakBSD (curve (27*(p:ℚ)^3))) := by
  have hn : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  constructor <;> intro htop hne
  · apply (weakBSD_partner _ (pow_ne_zero 3 hn)).mp
    simpa [curve] using OMAJ0T.weakBSD_cube_prime_le_113 p hp h5 htop hne
  · rw [show 27*(p:ℚ)^3= -27*(-(p:ℚ)^3) by ring]
    apply (weakBSD_partner _ (neg_ne_zero.mpr (pow_ne_zero 3 hn))).mp
    simpa [curve] using OMAJ0T.weakBSD_cube_neg_prime_le_157 p hp h5 htop hne

theorem rank_two (t : ℤ) (ht : t∈({37,-61,193,-157,349,373,-397}:Finset ℤ)) :
    AtRank ((-3*(t:ℚ))^3) 2 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rw [show (-3*(t:ℚ))^3= -27*(t:ℚ)^3 by ring]
  rcases ht with h|h|h|h|h|h|h <;> subst t
  · apply partner_atRank (by norm_num)
    · convert OMAR2JF.weakBSD_cube_37 using 1 <;> norm_num [curve]
    · rw [show ((37:ℤ):ℚ)^3=(50653:ℚ) by norm_num]
      exact OMAIS.leadI_finrank_cube_37_two
  · apply partner_atRank (by norm_num)
    · convert OMAR2JF.weakBSD_cube_neg_61 using 1 <;> norm_num [curve]
    · rw [show ((-61:ℤ):ℚ)^3=(-226981:ℚ) by norm_num]
      exact OMAIS.leadI_finrank_cube_neg_61_two
  · apply partner_atRank (by norm_num)
    · convert OMAR2JF.weakBSD_cube_193 using 1 <;> norm_num [curve]
    · rw [show ((193:ℤ):ℚ)^3=(7189057:ℚ) by norm_num]
      exact OMAIS.leadI_finrank_cube_193_two
  · apply partner_atRank (by norm_num)
    · convert OMAR2JF.weakBSD_cube_neg_157 using 1 <;> norm_num [curve]
    · rw [show ((-157:ℤ):ℚ)^3=(-3869893:ℚ) by norm_num]
      exact OMAIS.leadI_finrank_cube_neg_157_two
  · apply partner_atRank (by norm_num)
    · convert OMAR2JF.weakBSD_cube_349 using 1 <;> norm_num [curve]
    · rw [show ((349:ℤ):ℚ)^3=(42508549:ℚ) by norm_num]
      exact OMAIS.leadI_finrank_cube_349_two
  · apply partner_atRank (by norm_num)
    · convert OMAR2JF.weakBSD_cube_373 using 1 <;> norm_num [curve]
    · rw [show ((373:ℤ):ℚ)^3=(51895117:ℚ) by norm_num]
      exact OMAIS.leadI_finrank_cube_373_two
  · apply partner_atRank (by norm_num)
    · convert OMAR2JF.weakBSD_cube_neg_397 using 1 <;> norm_num [curve]
    · rw [show ((-397:ℤ):ℚ)^3=(-62570773:ℚ) by norm_num]
      exact OMAIS.leadI_finrank_cube_neg_397_two

end BSDMordellCompanions

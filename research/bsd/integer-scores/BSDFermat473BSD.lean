import BSDFermat473Rank
import BSDFermat473Tail
import BSDFermatCubicCriterion
import BSDFermatTwoMoments
import BSDMordellCompanions

/-! The rank-three specialization at t = -1/3. Its cubic Mellin
moment is positive. The classical rank-one implication suffices for
weak BSD on both members of the three-isogenous pair. -/
namespace BSDFermat473BSD
open BSDFermatCubicCriterion BSDFermatTwistParity BSDFermatTwistCoefficients
open WeierstrassCurve.Affine
noncomputable section

private theorem free : Squarefree (473:ℤ).natAbs := by decide +kernel

private theorem away : Away (473:ℤ).natAbs := by
  change Away 473
  intro p hp h
  rw [show 473=11*43 by decide] at h
  rcases hp.dvd_mul.mp h with a|a
  · exact ((Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 11) p a).resolve_left hp.ne_one) ▸ (by decide)
  · exact ((Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 43) p a).resolve_left hp.ne_one) ▸ (by decide)

theorem cubic_positive : 0< integral 473 3 := by
  obtain ⟨hl,hu⟩ := BSDFermatTwoMoments.scale_interval 473 (1/392) (1/389)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply positive_of_check 473 2048 (by decide) (1/392) (1/389) (by norm_num) (by norm_num) hl hu
  rw [show (1:ℚ)/(1+1/392)=392/393 by norm_num]
  exact BSDFermat473Tail.upper.trans (by decide +kernel)

theorem order_cases {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E 473) L) :
    meromorphicOrderAt L 1=1 ∨ meromorphicOrderAt L 1=3 :=
  order_one_or_three (by decide) free away (by decide) cubic_positive.ne' hL

theorem higher_rank {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E 473) L)
    {r : ℕ} (hr : 2≤r) (ho : meromorphicOrderAt L 1=r) : Module.finrank ℤ (E 473).Point=r := by
  rcases order_cases hL with h|h
  · have : r=1 := by exact_mod_cast ho.symm.trans h
    omega
  · have : r=3 := by exact_mod_cast ho.symm.trans h
    rw [this]; exact BSDFermat473Rank.rank

theorem weakBSD_pair
    (one : ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E 473) L →
      meromorphicOrderAt L 1=1 → Module.finrank ℤ (E 473).Point=1) :
    NumberField.WeakBSD (E 473) ∧ BSDMordellCompanions.AtRank (16*(-1419:ℚ)^3) 3 := by
  have h := weakBSD_of_rank_one (by decide : (473:ℤ)%4=1) free away (by decide)
    cubic_positive.ne' BSDFermat473Rank.rank one
  refine ⟨h,?_⟩
  have e : E 473=BSDMordellScaling.curve (16*(473:ℚ)^3) := by norm_num [E]
  have rank := BSDFermat473Rank.rank
  change Module.finrank ℤ (E 473).Point=3 at rank
  rw [e] at h rank
  rw [show 16*(-1419:ℚ)^3= -27*(16*(473:ℚ)^3) by norm_num]
  exact BSDMordellCompanions.partner_atRank (by norm_num) h rank

end
end BSDFermat473BSD

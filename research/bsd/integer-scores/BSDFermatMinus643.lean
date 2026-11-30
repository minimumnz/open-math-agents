import BSDFermatRankDivisibility
import BSDFermatSecondOrderTest
import BSDMordellRankWitness

/-! The twist by −643 has rational rank two and a vanishing central value.
Its weak BSD statement reduces to nonvanishing of the second logarithmic moment. -/
namespace BSDFermatMinus643
open BSDFermatTwistCoefficients BSDFermatTwistParity BSDFermatCentralTest BSDFermatSecondOrderTest
open BSDMordellScaling BSDFermatRankDivisibility BSDFermatTwistPowers

private theorem sf : Squarefree (-643:ℤ).natAbs := (by norm_num : Nat.Prime 643).squarefree

private theorem away : Away (-643:ℤ).natAbs :=
  BSDMordellPrior.OMAF36.leadF2_prime_factors (by norm_num : Nat.Prime 643) (by decide)

theorem rank_two : Module.finrank ℤ (E (-643)).Point=2 := by
  have up := rank_bound (D:=-643) (by decide) sf
  rw [show count (-643:ℤ).natAbs=1 by decide +kernel] at up
  refine (by simpa using up : Module.finrank ℤ (E (-643)).Point≤2).antisymm ?_
  let b : ℤ := -3100847654448
  have : (curve (b:ℚ)).IsElliptic := elliptic (by norm_num [b])
  have equiv := scale (b:=(-4253563312:ℚ)) (c:=(b:ℚ)) (u:=3) (by norm_num) (by norm_num [b])
  have lo := BSDMordellRankWitness.integral_rank_two (b:=b) (x:=18004) (y:=1653796)
    (X:=104809) (Y:=35143165) (p:=5) (q:=7) (by decide +kernel) (by decide +kernel)
    (by norm_num [b]) (by norm_num [b]) (by decide +kernel) (by decide +kernel)
  rw [show E (-643)=(curve (-4253563312:ℚ)).toAffine by norm_num [E],equiv.toIntLinearEquiv.finrank_eq]
  exact lo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem central : score 643=0 := by decide +kernel

theorem order_ge_two {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation (E (-643)) L) : 2 ≤ meromorphicOrderAt L 1 :=
  (BSDFermatCentralExamples.order_ge_two_iff (by decide : (-643:ℤ)%4=1) sf away (by decide) hL).mpr central

theorem weakBSD_iff_second : WeierstrassCurve.Affine.NumberField.WeakBSD (E (-643)) ↔ second 643≠0 := by
  rw [weakBSD_rank_two_iff (by decide : (-643:ℤ)%4=1) sf away (by decide) rank_two]
  exact and_iff_right central

end BSDFermatMinus643

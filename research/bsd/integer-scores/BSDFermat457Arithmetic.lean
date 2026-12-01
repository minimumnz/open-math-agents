import BSDFermatRankDivisibility
import BSDMordellRankWitness

/-! Two rational three-isogeny descent classes and the central cusp sum for twist 457. -/
namespace BSDFermat457Arithmetic
open BSDFermatTwistParity BSDFermatRankDivisibility BSDFermatTwistPowers BSDFermatCentralTest

theorem rank_two : Module.finrank ℤ (E 457).Point=2 := by
  have upper := rank_bound (D:=457) (by decide) (by exact (by norm_num : Nat.Prime 457).squarefree)
  rw [show count (457:ℤ).natAbs=1 by decide +kernel] at upper
  refine (by simpa using upper : Module.finrank ℤ (E 457).Point≤2).antisymm ?_
  exact BSDMordellRankWitness.integral_rank_two (b:=1527103888) (x:=43872) (y:=9189356)
    (X:=9660) (Y:=927468) (p:=5) (q:=17) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem central : score 457=0 := by decide +kernel

end BSDFermat457Arithmetic

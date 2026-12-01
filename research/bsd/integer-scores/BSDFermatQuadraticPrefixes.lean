import BSDQuadraticSpline
import BSDLogSplineMoment
import BSDFermatCoefficientTable

/-! Exact signed quadratic certificates for twists 109 and 457. -/
namespace BSDFermatQuadraticPrefixes
open BSDQuadraticSpline BSDFermatCoefficientTable BSDLogSplineMoment

def cert (d B N L : ℕ) : Prop :=
  let r := run 1048576 (adjusted (twisted d (base B))) N
  r.valid=true ∧ 2*max 0 (-r.linear)+max 0 (-r.mass) ≤ 1048576*(L:ℤ)

instance (d B N L : ℕ) : Decidable (cert d B N L) := by unfold cert; infer_instance

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem twist109 : cert 109 42 1307 8 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem twist457 : cert 457 53 2100 2 := by decide +kernel

end BSDFermatQuadraticPrefixes

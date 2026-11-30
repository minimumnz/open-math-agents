import BSDLogSplineMoment
import BSDFermatCoefficientTable
import BSDFermatPairBSD

/-! The fixed-precision logarithmic prefix test can fail on a twist of exact
analytic rank two. The twist by 109 supplies a kernel-checked control. -/
namespace BSDFermatSplineControl
open BSDLogSplineMoment BSDLogSplineCertificate BSDFermatCoefficientTable BSDFermatTwistTheta

private def coeff := twisted 109 (base 33)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem check : (run 1048576 (adjusted coeff) 786).valid=false := by decide +kernel

theorem fails_109 {N : ℕ} (hn : 786≤N) : (run 1048576 (adjusted (c 109)) N).valid=false := by
  have eq := run_congr 1048576 (a:=adjusted coeff) (b:=adjusted (c 109)) 786 (by
    intro j hj
    have e : coeff (j+1)=c 109 (j+1) := correct (by norm_num : Nat.Prime 109) 33 _ (by omega)
    simp only [adjusted,e])
  cases valid : (run 1048576 (adjusted (c 109)) N).valid with
  | false => rfl
  | true =>
    have prev := valid_prefix _ _ hn valid
    have no : false=true := check.symm.trans ((congrArg State.valid eq).trans prev)
    cases no

theorem rank_two_control {N : ℕ} (hn : 786≤N) :
    BSDMordellCompanions.AtRank 20720464 2 ∧ (run 1048576 (adjusted (c 109)) N).valid=false :=
  ⟨BSDFermatPairBSD.twist109,fails_109 hn⟩

end BSDFermatSplineControl

import BSDLogSplineMoment
import BSDFermatCoefficientTable

/-! A finite integer computation for the first 3584 coefficients of the twist by −643. -/
namespace BSDFermat643Prefix
open BSDLogSplineCertificate BSDLogSplineMoment BSDFermatCoefficientTable BSDFermatTwistTheta BSDSecondIntegral

private def coeff := twisted 643 (base 70)

private theorem eq_coeff (n : ℕ) (hn : n<3585) : coeff n=c 643 n :=
  correct (by norm_num : Nat.Prime 643) 70 n (by omega)

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
private theorem checked :
    let s := run 1048576 (adjusted coeff) 3584
    s.valid=true ∧ 0 ≤ s.slope := by decide +kernel

theorem lower {k : ℝ} (hk : 0<k) :
    J k ≤ 8 * ∑ j ∈ Finset.range 3584, (c 643 (j+1):ℝ)*J (k*(j+1:ℝ)) := by
  have H := prefix_bound (P:=1048576) (N:=3584) (by decide) (by decide) coeff checked.1 checked.2 hk
  convert H using 2
  apply Finset.sum_congr rfl; intro j hj
  rw [eq_coeff _ (by have := Finset.mem_range.mp hj; omega)]

end BSDFermat643Prefix

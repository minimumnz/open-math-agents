import BSDQuarticLatticeBound

/-! Four signed integer block sums, followed by the annulus bound. -/
namespace BSDQuarticBlockMasses
open BSDQuarticCoefficients BSDQuarticLatticeBound

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def sums (j : ℕ) : ℕ :=
  if j<5 then (#[1896, 2356, 2569, 3105, 3831] : Array ℕ)[j]! else cap (j*1024) 1024

private theorem b1 : mass 1024 1024=sums 1 := by decide +kernel
private theorem b2 : mass 2048 1024=sums 2 := by decide +kernel
private theorem b3 : mass 3072 1024=sums 3 := by decide +kernel
private theorem b4 : mass 4096 1024=sums 4 := by decide +kernel

theorem mass_bound {j : ℕ} (hj : 0 < j) : mass (j*1024) 1024 ≤ sums j := by
  by_cases h : j<5
  · interval_cases j
    · exact b1.le
    · exact b2.le
    · exact b3.le
    · exact b4.le
  · rw [sums,if_neg h]
    exact mass_le _ _

end BSDQuarticBlockMasses

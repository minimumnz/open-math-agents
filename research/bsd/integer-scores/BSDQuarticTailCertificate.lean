import BSDQuarticBlockMasses
import BSDQuarticTailData

/-! Upper bound for the infinite negative-coefficient estimate. -/
namespace BSDQuarticTailCertificate
open BSDQuarticCoefficients BSDMomentBlocks BSDQuarticTailBounds BSDQuarticTailData

theorem upper : BSDSecondCertificate.majorant coeff q 196608 < 4/25 := by
  have hs (i : Fin 192) : block coeff q (i.val*1024) 1024 + q^1024*U (i.val+1)≤U i.val := by
    have hf := mul_le_mul_of_nonneg_right decay (U_nonneg (i.val+1))
    rcases Nat.eq_zero_or_pos i.val with hz|hp
    · rw [hz] at hf ⊢
      exact (add_le_add head_block hf).trans head
    · have hc := coarse (i.val*1024) 1024 (by positivity)
      have hm : (mass (i.val*1024) 1024:ℚ)≤BSDQuarticBlockMasses.sums i.val := by
        exact_mod_cast BSDQuarticBlockMasses.mass_bound hp
      have h := hc.trans (div_le_div_of_nonneg_right hm (sq_nonneg _))
      exact (add_le_add h hf).trans (numeric i hp)
  exact (bound coeff q 1024 192 U (by norm_num [q]) hs last).trans_lt total

end BSDQuarticTailCertificate

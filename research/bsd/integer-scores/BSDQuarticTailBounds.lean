import BSDQuarticCoefficients
import BSDMomentBlocks

/-! Rational estimates for summing the fourth-moment coefficient certificate
in blocks of 1024. -/
namespace BSDQuarticTailBounds
open BSDMomentBlocks BSDQuarticCoefficients

def q : ℚ := 18640/18641
def factor : ℚ := 18640/(18640+1024)

theorem decay : q^1024 ≤ factor := by
  unfold q factor
  have hh := one_add_mul_le_pow_of_sq_nonneg (a:=(1/18640:ℚ)) (by norm_num) (by norm_num) (by norm_num) 1024
  have he : (18640/18641:ℚ)=(1+1/18640)⁻¹ := by norm_num
  rw [he,inv_pow,inv_le_comm₀ (by positivity) (by norm_num)]
  norm_num1 at hh ⊢
  exact hh

theorem coarse (s b : ℕ) (hs : 0<s) :
    block coeff q s b ≤ (mass s b:ℚ)/(s:ℚ)^2 := by
  unfold block mass
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  have hn : (0:ℚ)≤ max 0 (-(coeff (s+i):ℚ)) := le_max_left _ _
  have hm : ((-(coeff (s+i))).toNat:ℚ)=max 0 (-(coeff (s+i):ℚ)) := by
    rcases le_or_gt 0 (-(coeff (s+i))) with h|h
    · rw [max_eq_right (by exact_mod_cast h),←Int.cast_natCast,Int.toNat_of_nonneg h,Int.cast_neg]
    · rw [max_eq_left (by exact_mod_cast h.le),Int.toNat_eq_zero.mpr h.le]; norm_num
  rw [hm]
  have hpow : q^i≤1 := pow_le_one₀ (by norm_num [q]) (by norm_num [q])
  have hle : (s:ℚ)^2≤((s:ℚ)+i)^2 := pow_le_pow_left₀ (Nat.cast_nonneg s) (le_add_of_nonneg_right (Nat.cast_nonneg i)) 2
  calc
    _ ≤ max 0 (-(coeff (s+i):ℚ))/((s:ℚ)+i)^2 := by gcongr; simpa using mul_le_mul_of_nonneg_left hpow hn
    _ ≤ _ := div_le_div_of_nonneg_left hn (sq_pos_of_pos (by exact_mod_cast hs)) hle

theorem head_block : block coeff q 0 1024 ≤ block coeff 1 0 1024 := by
  unfold block; apply Finset.sum_le_sum; intro i hi
  simp only [one_pow,mul_one]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=i) (by norm_num [q]) (by norm_num [q] : q≤1))
    (by positivity : (0:ℚ)≤ max 0 (-(coeff (0+i):ℚ)))

end BSDQuarticTailBounds

import BSDLevel92Integral
import BSDShortFourierCoefficients

/-! The first elliptic coefficients of the level-92 lattice formula. -/
namespace BSDLevel92Prefix
open BSDLevel92Integral BSDRankZeroIsogenyClass BSDShortFourierCoefficients

private theorem table (i : Fin 8) : coefficient (i.val+1) = ![1,0,-3,0,-2,0,-4,0] i := by
  fin_cases i <;> decide +kernel

theorem agrees {n : ℕ} (hn : n≤8) : coefficient n=(short (-1) 1).LFunction n := by
  cases n with
  | zero => rw [show coefficient 0=0 by decide +kernel]; simp
  | succ k =>
    let i : Fin 8 := ⟨k,by omega⟩
    exact (table i).trans (prefix_m1.1 i).symm

end BSDLevel92Prefix

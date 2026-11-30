import BSDRamifiedTheta
import BSDLevel92Euler

/-! Exact agreement is preserved on multiplying any Fourier index by 23.
Only odd indices prime to 23 above eight remain in the level-92 criterion. -/
namespace BSDLevel92Away
open BSDOddThetaCoefficients BSDRankZeroIsogenyClass WeierstrassCurve

theorem agrees_23 (k n : ℕ) : coefficient (23^k*n)=(short (-1) 1).LFunction (23^k*n) ↔
    coefficient n=(short (-1) 1).LFunction n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_assoc,BSDRamifiedTheta.coefficient_23,BSDLevel92Euler.coefficient_23,ih]

theorem towers (k n : ℕ) (hn : n≤8) : coefficient (23^k*n)=(short (-1) 1).LFunction (23^k*n) :=
  (agrees_23 k n).mpr (prefix_agrees hn)

theorem weakBSD_of_away (counts : ∀ n : ℕ, 8<n → Odd n → ¬23∣n → coefficient n=(short (-1) 1).LFunction n) :
    Affine.NumberField.WeakBSD (short (-1) 1) := by
  apply BSDOddThetaFricke.weakBSD_of_remaining
  intro n hn odd
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n≠0) 23 (by decide)
  apply (agrees_23 k m).mpr
  by_cases small : m≤8
  · exact prefix_agrees small
  · exact counts m (by omega) (Nat.odd_mul.mp odd).2 hm

end BSDLevel92Away

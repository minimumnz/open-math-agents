import BSDQuadraticSpline
import BSDLogSplineMoment

/-! A uniform endpoint error for coefficients with the elliptic curve growth bound. -/
namespace BSDQuadraticSplineCost
open BSDQuadraticSpline BSDLogSplineMoment

private theorem bounds (P : ℕ) (a : ℕ → ℤ) (N : ℕ)
    (ha : ∀ j<N, -(25:ℤ)*(j+1) ≤ a j) :
    let r := run P a N
    (-25:ℤ)*P*N ≤ r.mass ∧ (-25:ℤ)*P*N ≤ r.linear := by
  induction N with
  | zero => simp [run]
  | succ j ih =>
    let r := run P a j
    let K : ℤ := -25*P
    let s := r.mass+(P*a j)/(j+1:ℤ)
    have prev := ih (fun i hi ↦ ha i (by omega))
    have k0 : K≤0 := by dsimp [K]; linarith [Int.natCast_nonneg P]
    have inc : K ≤ (P*a j)/(j+1:ℤ) := by
      apply (Int.le_ediv_iff_mul_le (by omega : 0<(j+1:ℤ))).mpr
      have h := mul_le_mul_of_nonneg_left (ha j (by omega)) (Int.natCast_nonneg P)
      dsimp [K]; linarith only [h]
    have hs : K*((j:ℤ)+1) ≤ s := by dsimp [s,K]; linarith only [prev.1,inc]
    have hb : K ≤ move j s := by
      unfold move; split_ifs with h
      · exact k0.trans (Int.ediv_nonneg h (by omega))
      · exact (Int.le_ediv_iff_mul_le (by omega : 0<(j+1:ℤ))).mpr hs
    refine ⟨?_,?_⟩
    · change K*((j+1:ℕ):ℤ) ≤ s
      simpa only [Nat.cast_succ] using hs
    · change -25*(P:ℤ)*((j+1:ℕ):ℤ) ≤ r.linear+move j s
      push_cast; dsimp [K] at hb
      linarith only [prev.2,hb]

/-- A conductor-independent budget for negative endpoint slopes. -/
theorem endpoint (P : ℕ) (a : ℕ → ℤ) (N : ℕ)
    (ha : ∀ j<N, -(3:ℤ)*(j+1) ≤ a (j+1)) :
    let r := run P (adjusted a) N
    2*max 0 (-r.linear)+max 0 (-r.mass) ≤ (P:ℤ)*(75*N:ℕ) := by
  have est := bounds P (adjusted a) N fun j hj ↦ by
    have h := ha j hj
    unfold adjusted; split_ifs <;> omega
  let r := run P (adjusted a) N
  have z : (0:ℤ)≤25*P*N := by positivity
  have B : max 0 (-r.linear) ≤ 25*P*N := max_le z (by linarith only [est.2])
  have S : max 0 (-r.mass) ≤ 25*P*N := max_le z (by linarith only [est.1])
  change 2*max 0 (-r.linear)+max 0 (-r.mass) ≤ _
  push_cast; linarith only [B,S]

end BSDQuadraticSplineCost

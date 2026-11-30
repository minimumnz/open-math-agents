import Mathlib

namespace ThreeFree.Curves
open Polynomial

/-- Remove a bounded loss of powers of three from a product congruence. -/
theorem cancel_loss (s h : ℕ) (a b : ℤ) (ha : ¬ (3 : ℤ)^h ∣ a)
    (hab : (3 : ℤ)^(s+h) ∣ a*b) : (3 : ℤ)^s ∣ b := by
  induction h generalizing a with
  | zero => simp at ha
  | succ h ih =>
    by_cases hd : (3 : ℤ) ∣ a
    · obtain ⟨c,rfl⟩ := hd
      apply ih c
      · intro hc
        apply ha
        simpa [pow_succ, mul_comm] using (mul_dvd_mul_left (3:ℤ) hc)
      · rw [Nat.add_succ, pow_succ, mul_comm ((3:ℤ)^(s+h)), mul_assoc] at hab
        exact (mul_dvd_mul_iff_left (by norm_num : (3:ℤ) ≠ 0)).mp hab
    · apply (show Prime (3:ℤ) by norm_num).pow_dvd_of_dvd_mul_left s hd
      exact dvd_trans (pow_dvd_pow _ (by omega : s ≤ s + (h+1))) hab

noncomputable def wronskian (P Q : ℤ[X]) := P * Q.derivative - Q * P.derivative

/-- Integral divided difference in a fixed projective direction. -/
theorem wedge_expansion (P Q : ℤ[X]) (n m : ℤ) :
    ∃ c : ℤ, P.eval n * Q.eval m - Q.eval n * P.eval m =
      (m-n) * ((wronskian P Q).eval n + (m-n)*c) := by
  obtain ⟨p,hp⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add n (m-n)
  obtain ⟨q,hq⟩ := Q.exists_mul_sq_add_linear_part_eq_eval_add n (m-n)
  rw [show n+(m-n)=m by ring] at hp hq
  refine ⟨P.eval n*q-Q.eval n*p, ?_⟩
  simp only [wronskian,eval_sub,eval_mul]
  rw [←hp,←hq]
  ring

/-- Two nearby parameters with the same projective image modulo a high
power of three agree to all but h ternary digits away from the critical set. -/
theorem parameter_congruence (P Q : ℤ[X]) (n m : ℤ) (s h : ℕ)
    (regular : ¬ (3:ℤ)^h ∣ (wronskian P Q).eval n)
    (nearby : (3:ℤ)^h ∣ m-n)
    (same : (3:ℤ)^(s+h) ∣ P.eval n*Q.eval m-Q.eval n*P.eval m) :
    (3:ℤ)^s ∣ m-n := by
  obtain ⟨c,hc⟩ := wedge_expansion P Q n m
  rw [hc,mul_comm] at same
  apply cancel_loss s h _ _ _ same
  intro hb
  apply regular
  exact (dvd_add_left (dvd_mul_of_dvd_left nearby c)).mp hb

/-- Equality of two scaled output pairs forces the wedge congruence. -/
theorem output_wedge (x y X Y u v : ℤ) (s : ℕ) (hu : ¬ (3:ℤ) ∣ u)
    (hx : (3:ℤ)^s ∣ u*x-v*X) (hy : (3:ℤ)^s ∣ u*y-v*Y) :
    (3:ℤ)^s ∣ x*Y-y*X := by
  apply (show Prime (3:ℤ) by norm_num).pow_dvd_of_dvd_mul_left s hu
  convert dvd_sub (dvd_mul_of_dvd_left hx Y) (dvd_mul_of_dvd_left hy X) using 1
  ring

/-- Fixing a regular parameter leaves at most h ternary digits undetermined
in the unit scale of a specified output. -/
theorem scale_congruence (P Q : ℤ[X]) (n u v : ℤ) (s h : ℕ)
    (regular : ¬ (3:ℤ)^h ∣ (wronskian P Q).eval n)
    (hx : (3:ℤ)^(s+h) ∣ (u-v)*P.eval n)
    (hy : (3:ℤ)^(s+h) ∣ (u-v)*Q.eval n) : (3:ℤ)^s ∣ u-v := by
  by_cases hp : (3:ℤ)^h ∣ P.eval n
  · have hq : ¬ (3:ℤ)^h ∣ Q.eval n := by
      intro hd
      apply regular
      simp only [wronskian,eval_sub,eval_mul]
      exact dvd_sub (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_left hd _)
    rw [mul_comm] at hy
    exact cancel_loss s h _ _ hq hy
  · rw [mul_comm] at hx
    exact cancel_loss s h _ _ hp hx

end ThreeFree.Curves

import OMAReductions.R_oeis_a340745_R1

/-!
An integer offset h for a possible rounding error forces exp(h-c) into a
shrinking interval around a half integer. The two subproblems respectively
admit finite interval certification and ask for unbounded Diophantine
separation. This is a sufficient arithmetic route. All statements involving
the limit use the original inverse orbit.
-/

open Real Filter OMA.S_oeis_a340745
open scoped Topology

namespace OMA.R_oeis_a340745_R1_H2_R1

/-- A potential crossing occurs within a shrinking interval about a half integer. -/
theorem half_window {n c h : ℝ} (hn : 2 ≤ n)
    (hl : h < log n + c + 1/(2*n))
    (hu : log n + c + 1/(2*n) ≤ h + 1/(3*n^2)) :
    n + 1/2 - 1/(3*n) ≤ exp (h-c) ∧
    exp (h-c) < n + 1/2 + 1/(4*n-2) := by
  have hp : 0 < n := by linarith
  have h2 : 0 < 2*n := by positivity
  have h4 : 0 < 4*n-2 := by linarith
  have ident : exp (h-c) = n * exp (h-c-log n) := by
    rw [← exp_log hp] at ⊢
    simp only [log_exp]
    rw [← exp_add]; ring_nf
  rw [ident]
  constructor
  · have hlower := Real.add_one_le_exp (h-c-log n)
    calc
      _ = n*(1+1/(2*n)-1/(3*n^2)) := by field_simp
      _ ≤ n * exp (h-c-log n) := by apply mul_le_mul_of_nonneg_left _ hp.le; linarith
  · have hex := Real.add_one_le_exp (-(1/(2*n)))
    rw [Real.exp_neg] at hex
    have hden : 0 < 1-1/(2*n) := by
      have : 1/(2*n) < 1 := (div_lt_one h2).mpr (by linarith)
      linarith
    have hprod : 1-1/(2*n) ≤ (exp (1/(2*n)))⁻¹ := by linarith
    have hbound : exp (1/(2*n)) ≤ (1-1/(2*n))⁻¹ := by
      simpa using inv_anti₀ hden hprod
    calc
      _ < n * exp (1/(2*n)) := mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith)) hp
      _ ≤ n * (1-1/(2*n))⁻¹ := mul_le_mul_of_nonneg_left hbound hp.le
      _ = _ := by
        rw [show 1-1/(2*n)=(2*n-1)/(2*n) by field_simp, inv_div,
          show 4*n-2=2*(2*n-1) by ring]
        set d : ℝ := 2*n-1 with hd
        have nz : d ≠ 0 := by dsimp [d]; linarith
        field_simp [nz] <;> rw [hd] <;> ring

def H1 : Prop := ∀ c : ℝ,
  Tendsto (fun k : ℕ => (k:ℝ)-1/inverseOrbit k+log (inverseOrbit k)) atTop (𝓝 c) →
  ∀ (n : ℕ) (h : ℤ), 2 ≤ n → n ≤ 10^200 →
    exp (h-c) < (n:ℝ)+1/2-1/(3*n) ∨ (n:ℝ)+1/2+1/(4*n-2) ≤ exp (h-c)

def H2 : Prop := ∀ c : ℝ,
  Tendsto (fun k : ℕ => (k:ℝ)-1/inverseOrbit k+log (inverseOrbit k)) atTop (𝓝 c) →
  ∀ (n : ℕ) (h : ℤ), 10^200 < n →
    exp (h-c) < (n:ℝ)+1/2-1/(3*n) ∨ (n:ℝ)+1/2+1/(4*n-2) ≤ exp (h-c)

theorem main : H1 → H2 → OMA.R_oeis_a340745_R1.H2 := by
  intro finite tail c hc n k hn
  dsimp only
  intro lo hi
  let h : ℤ := (k:ℤ)-n
  have hev : (h:ℝ) = (k:ℝ)-n := by dsimp [h]; push_cast; rfl
  have a : (h:ℝ) < log n+c+1/(2*n) := by rw [hev]; linarith
  have b : log n+c+1/(2*n) ≤ h+1/(3*(n:ℝ)^2) := by rw [hev]; linarith
  obtain ⟨left,right⟩ := half_window (by exact_mod_cast hn : (2:ℝ) ≤ n) a b
  have outside := if small : n ≤ 10^200 then finite c hc n h hn small
                  else tail c hc n h (Nat.lt_of_not_ge small)
  exact (outside.elim (not_lt_of_ge left) (not_le_of_gt right)).elim

end OMA.R_oeis_a340745_R1_H2_R1

import Mathlib

/-! The arithmetic map from a balanced three-square representation to an
ordered representation in Zhi-Wei Sun's Conjecture 4.9(ii).
Source: https://arxiv.org/abs/1604.06723 -/

namespace SunOrdered

private theorem parityOr (a : ℕ) : a = 2 * (a / 2) ∨ a = 2 * (a / 2) + 1 := by omega

private theorem squareResidue (u : ℕ) : u ^ 2 % 4 = u % 2 := by
  rcases parityOr u with he | ho
  · have hh : u ^ 2 = 4 * (u / 2) ^ 2 := by
      conv_lhs => rw [he]
      ring
    rw [hh, Nat.mul_mod_right]
    omega
  · have hh : u ^ 2 = 4 * ((u / 2) ^ 2 + u / 2) + 1 := by
      conv_lhs => rw [ho]
      ring
    rw [hh, Nat.mul_add_mod_self_left]
    omega

/-- The odd coordinate becomes `z`. Doubling the other two coordinates
of the resulting tuple recovers the original triple in one of three orders. -/
theorem ofBalanced {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hbal : c ≤ 2 * a)
    (hmod : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 1) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧
      4 * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 4 + a ^ 2 + b ^ 2 + c ^ 2 ∧
      ((a = z ∧ b = 2*x ∧ c = 2*y) ∨ (a = 2*x ∧ b = z ∧ c = 2*y) ∨
       (a = 2*x ∧ b = 2*y ∧ c = z)) := by
  have h : (a % 2 + b % 2 + c % 2) % 4 = 1 := by
    calc
      _ = ((a^2 % 4 + b^2 % 4) % 4 + c^2 % 4) % 4 := by
        simp only [squareResidue]; omega
      _ = _ := by simpa only [← Nat.add_mod] using hmod
  rcases parityOr a with ae | ao <;> rcases parityOr b with be | bo <;>
    rcases parityOr c with ce | co
  all_goals first | omega | skip
  · refine ⟨a/2, b/2, c, by omega, by omega, ?_, Or.inr (Or.inr ⟨ae, be, rfl⟩)⟩
    nlinarith only [congrArg (fun v : ℕ => v ^ 2) ae, congrArg (fun v : ℕ => v ^ 2) be]
  · refine ⟨a/2, c/2, b, by omega, by omega, ?_, Or.inr (Or.inl ⟨ae, rfl, ce⟩)⟩
    nlinarith only [congrArg (fun v : ℕ => v ^ 2) ae, congrArg (fun v : ℕ => v ^ 2) ce]
  · refine ⟨b/2, c/2, a, by omega, by omega, ?_, Or.inl ⟨rfl, be, ce⟩⟩
    nlinarith only [congrArg (fun v : ℕ => v ^ 2) be, congrArg (fun v : ℕ => v ^ 2) ce]

end SunOrdered

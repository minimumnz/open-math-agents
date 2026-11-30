import Mathlib

/-! Atkin–Swinnerton-Dyer prime-power congruences identify an integral
Hecke eigenvalue exactly. The determinant argument also covers nonordinary primes. -/
namespace BSDHeckeTraceRigidity

theorem determinant (p c : ℤ) (u : ℕ → ℤ) (h₀ : u 0=1) (h₁ : u 1=c)
    (rec : ∀ j, u (j+2)=c*u (j+1)-p*u j) (n : ℕ) :
    u (n+1)^2-u n*u (n+2)=p^(n+1) := by
  induction n with
  | zero => simp [rec 0,h₀,h₁]; ring
  | succ n ih =>
    change u (n+2)^2-u (n+1)*u (n+3)=p^(n+2)
    rw [pow_succ p (n+1),←ih]
    linear_combination u (n+2)*rec n-u (n+1)*rec (n+1)

private theorem all_powers {p : ℕ} (hp : 1<p) (z : ℤ) (dvd : ∀ j : ℕ, (p:ℤ)^j∣z) : z=0 := by
  by_contra h
  let k := z.natAbs
  have pos : 0 < k := Int.natAbs_pos.mpr h
  have le : p^k ≤ k := by
    apply Nat.le_of_dvd pos
    simpa using (Int.natAbs_dvd_natAbs.mpr (dvd k))
  have big := lt_of_lt_of_le k.lt_two_pow_self (Nat.pow_le_pow_left (by omega : 2≤p) k)
  omega

/-- It suffices to know the three-term congruences at prime powers of
exponent at least two. The integer p can even be composite. -/
theorem identify {p : ℕ} (hp : 1<p) (c a : ℤ) (u : ℕ → ℤ) (h₀ : u 0=1) (h₁ : u 1=c)
    (rec : ∀ j, u (j+2)=c*u (j+1)-(p:ℤ)*u j)
    (asd : ∀ j, (p:ℤ)^(j+2)∣u (j+2)-a*u (j+1)+(p:ℤ)*u j) : c=a := by
  let d := c-a
  have rows (j : ℕ) : (p:ℤ)^j∣d*u j := by
    cases j with
    | zero => simp
    | succ j =>
      apply dvd_trans (pow_dvd_pow (p:ℤ) (show j+1≤j+2 by omega))
      have e : d*u (j+1)=u (j+2)-a*u (j+1)+(p:ℤ)*u j := by
        dsimp [d]; rw [rec j]; ring
      rw [e]; exact asd j
  have divisible (n : ℕ) : (p:ℤ)^(n+1)∣d^2 := by
    obtain ⟨x,hx⟩ := rows n
    obtain ⟨y,hy⟩ := rows (n+1)
    obtain ⟨z,hz⟩ := rows (n+2)
    have eq : d^2*(p:ℤ)^(n+1)=(p:ℤ)^(n+1)*((p:ℤ)^(n+1)*(y^2-x*z)) := by
      calc
        _ = (d*u (n+1))^2-(d*u n)*(d*u (n+2)) := by
          rw [←determinant (p:ℤ) c u h₀ h₁ rec n]; ring
        _ = _ := by rw [hx,hy,hz]; ring
    refine ⟨y^2-x*z,?_⟩
    apply mul_right_cancel₀ (pow_ne_zero (n+1) (by exact_mod_cast (by omega : p≠0) : (p:ℤ)≠0))
    calc
      _ = _ := eq
      _ = _ := by ring
  have z := all_powers hp (d^2) (fun j ↦ by cases j with
    | zero => simp
    | succ j => exact divisible j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)

end BSDHeckeTraceRigidity

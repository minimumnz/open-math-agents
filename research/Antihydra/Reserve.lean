import SeedEight
namespace Antihydra

theorem credit_floor (a : ℕ → ℕ) (n k : ℕ) :
    switchCredit a n-(k:ℤ) ≤ switchCredit a (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n+(k+1)=(n+k)+1 by omega,switch_step]
    have low : -1 ≤ switchCounter (a (n+k)) := by unfold switchCounter; split_ifs <;> omega
    push_cast; omega

theorem extended_prefix (a : ℕ → ℕ) (init : a 0=8) (step : ∀ i, a (i+1)=3*a i/2)
    (n : ℕ) (hn : n ≤ 163819) :
    Nat.count (fun i => Odd (a i)) n ≤ 3*Nat.count (fun i => a i%4=3) n := by
  by_cases within : n ≤ 131072
  · exact switch_prefix a init step n within
  · have terminal := terminal_general a init step
    have h := credit_floor a 131072 (n-131072)
    rw [show 131072+(n-131072)=n by omega,terminal] at h
    unfold switchCredit at h
    omega
#print axioms extended_prefix
end Antihydra

import Mathlib

namespace Antihydra
abbrev State := ℕ × ℤ

def walk (delta : ℕ → ℤ) : ℕ → State → State × Bool
  | 0, (x,b) => ((3*x/2, b+delta x), decide (0 ≤ b+delta x))
  | j+1, s =>
    let (t, a) := walk delta j s
    let (u, b) := walk delta j t
    (u, a && b)

theorem walk_spec (delta : ℕ → ℤ) (s : ℕ → State)
    (step : ∀ i, s (i+1) = (3*(s i).1/2, (s i).2+delta (s i).1))
    (j i : ℕ) :
    (walk delta j (s i)).1 = s (i+2^j) ∧
    ((walk delta j (s i)).2 = true → ∀ k, i < k → k ≤ i+2^j → 0 ≤ (s k).2) := by
  induction j generalizing i with
  | zero =>
    simp only [walk,pow_zero,step i,decide_eq_true_eq]
    refine ⟨trivial,fun h k lo hi => ?_⟩
    have : k = i+1 := by omega
    simpa [this,step i] using h
  | succ j ih =>
    obtain ⟨first,left⟩ := ih i
    obtain ⟨second,right⟩ := ih (i+2^j)
    simp only [walk,first,Bool.and_eq_true,pow_succ]
    rw [show i + 2^j * 2 = i+2^j+2^j by omega]
    refine ⟨second,fun h k hk htop => ?_⟩
    by_cases mid : k ≤ i+2^j
    · exact left h.1 k hk mid
    · exact right h.2 k (by omega) htop

def counter (x : ℕ) : ℤ := if x%2=0 then 2 else -1

def switchCounter (x : ℕ) : ℤ := if x%4=3 then 2 else if x%2=1 then -1 else 0

end Antihydra

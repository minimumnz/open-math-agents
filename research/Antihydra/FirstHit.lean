import DyadicBound
namespace Antihydra
open Finset
open scoped Classical

def failure (x t : ℕ) := Even (orbit x t) ∧ switchCredit (orbit x) t < 0

def crosses (x n k : ℕ) := ∃ t, n≤t ∧ t≤n+k ∧ failure x t

theorem failure_shift (x q n : ℕ) : failure (x+2^(n+1)*q) n ↔ failure x n := by
  unfold failure
  rw [credit_shift,show 2^(n+1)*q=2^n*(2*q) by ring,orbit_shift,Nat.even_iff,Nat.even_iff]
  rw [show 3^n*(2*q)=2*(3^n*q) by ring]
  omega

private theorem split_alternating (N : ℕ) (f : ℕ → ℚ) :
    ∑ i∈range (2*N), f i = (∑ j∈range N, f (2*j)) + ∑ j∈range N, f (2*j+1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ, sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ]; ring

private theorem unsafe_mass (x n : ℕ) (bad : failure x n) : 1 ≤ massTerm n x := by
  rw [massTerm,marker,if_pos (Nat.even_iff.mp bad.1),mul_one]
  exact one_le_zpow₀ (by norm_num) (by have := bad.2; omega)

noncomputable def hitCount (x n k : ℕ) : ℚ :=
  ∑ q∈range (2^k), if crosses (x+2^(n+1)*q) n k then 1 else 0

/-- A finite-horizon maximal inequality retaining the accumulated balance. -/
theorem hit_bound (k n x : ℕ) : hitCount x n k ≤ (2:ℚ)^k * massTerm n x := by
  induction k generalizing x n with
  | zero =>
    have eq : crosses x n 0 ↔ failure x n := by
      unfold crosses; constructor
      · rintro ⟨t,l,u,h⟩
        obtain rfl : t=n := by omega
        exact h
      · intro h; exact ⟨n,by omega,by omega,h⟩
    simp only [hitCount,pow_zero,sum_range_one,mul_zero,add_zero,eq,one_mul]
    split
    · exact unsafe_mass _ _ (by assumption)
    · unfold massTerm marker; split <;> positivity
  | succ k ih =>
    by_cases bad : failure x n
    · have unit : hitCount x n (k+1) ≤ ∑ _q∈range (2^(k+1)), (1:ℚ) := by
        apply sum_le_sum; intro q _; split <;> norm_num
      calc _ ≤ _ := unit
           _ ≤ _ := by
             simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
             simpa using mul_le_mul_of_nonneg_left (unsafe_mass _ _ bad) (by positivity : 0≤(2:ℚ)^(k+1))
    · have tail (q : ℕ) : crosses (x+2^(n+1)*q) n (k+1) ↔ crosses (x+2^(n+1)*q) (n+1) k := by
        have safe := (failure_shift x q n).not.mpr bad
        unfold crosses
        constructor <;> rintro ⟨t,l,u,h⟩
        · refine ⟨t,?_,by omega,h⟩
          by_contra! le
          obtain rfl : t=n := by omega
          exact safe h
        · exact ⟨t,by omega,by omega,h⟩
      have split : hitCount x n (k+1) = hitCount x (n+1) k + hitCount (x+2^(n+1)) (n+1) k := by
        unfold hitCount
        rw [show 2^(k+1)=2*2^k by ring, split_alternating]
        simp_rw [tail]
        congr 1 <;> apply sum_congr rfl <;> intro i _
        · rw [show x+2^(n+1)*(2*i)=x+2^(n+1+1)*i by ring]
        · rw [show x+2^(n+1)*(2*i+1)=x+2^(n+1)+2^(n+1+1)*i by ring]
      rw [split]
      have two := add_le_add (ih (n+1) x) (ih (n+1) (x+2^(n+1)))
      rw [←mul_add] at two
      have upper := mul_le_mul_of_nonneg_left (term_pair n x) (by positivity : 0≤(2:ℚ)^k)
      have pos : 0 ≤ massTerm n x := by unfold massTerm marker; split <;> positivity
      exact two.trans (upper.trans (by rw [pow_succ]; nlinarith only [mul_nonneg (by positivity : 0≤(2:ℚ)^k) pos]))

#print axioms hit_bound
end Antihydra

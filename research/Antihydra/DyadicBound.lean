import OrbitLaw
namespace Antihydra
open Finset

/-- Continue an arbitrary observed orbit prefix through every dyadic lift
of its starting point. The bound retains its exact accumulated balance. -/
theorem lift_mass_bound (x n k : ℕ) :
    ∑ q∈range (2^k), massTerm (n+k) (x+2^(n+1)*q) ≤ (31/16:ℚ)^k*massTerm n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    let N := 2^k
    have period : 2^(n+1)*N=2^(n+k+1) := by
      dsimp [N]; rw [←pow_add]; congr 1; omega
    have split (q : ℕ) : x+2^(n+1)*(N+q)=(x+2^(n+1)*q)+2^(n+k+1) := by
      rw [←period]; ring
    rw [show 2^(k+1)=N+N by dsimp [N]; ring, sum_range_add, ←sum_add_distrib]
    simp_rw [split]
    calc _ ≤ ∑ q∈range N, (31/16:ℚ)*massTerm (n+k) (x+2^(n+1)*q) :=
               sum_le_sum fun q _ => term_pair (n+k) _
         _ = (31/16:ℚ)* ∑ q∈range N, massTerm (n+k) (x+2^(n+1)*q) := (mul_sum ..).symm
         _ ≤ _ := by
           have h := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℚ)≤31/16)
           dsimp only [N]
           rw [pow_succ (31/16:ℚ)]
           linarith

/-- Fraction of completions that violate the odd-run inequality at an even
cutoff. The uniform sample consists of all 2^k lifts, conditional on the
first n+1 parity bits of the specified starting value. -/
theorem lift_failure_fraction (x n k : ℕ) :
    (((range (2^k)).filter (fun q =>
      let a := orbit (x+2^(n+1)*q)
      Even (a (n+k)) ∧ 3*Nat.count (fun i => a i%4=3) (n+k) <
        Nat.count (fun i => Odd (a i)) (n+k))).card : ℚ) / 2^k ≤
        (31/32:ℚ)^k * massTerm n x := by
  let bad (q : ℕ) := Even (orbit (x+2^(n+1)*q) (n+k)) ∧
    3*Nat.count (fun i => orbit (x+2^(n+1)*q) i%4=3) (n+k) <
      Nat.count (fun i => Odd (orbit (x+2^(n+1)*q) i)) (n+k)
  have each (q : ℕ) : (if bad q then (1:ℚ) else 0) ≤ massTerm (n+k) (x+2^(n+1)*q) := by
    unfold massTerm
    by_cases h : bad q
    · rw [if_pos h]
      obtain ⟨e,loss⟩ := h
      rw [marker, if_pos (Nat.even_iff.mp e),mul_one]
      apply one_le_zpow₀ (by norm_num)
      unfold switchCredit
      omega
    · rw [if_neg h]
      unfold marker
      split <;> positivity
  change (((range (2^k)).filter bad).card : ℚ) / _ ≤ _
  rw [div_le_iff₀ (by positivity),card_filter]
  push_cast
  calc _ ≤ ∑ q∈range (2^k), massTerm (n+k) (x+2^(n+1)*q) := sum_le_sum fun q _ => each q
       _ ≤ _ := (lift_mass_bound x n k).trans_eq (by
         rw [show (31/16:ℚ)=(31/32)*2 by norm_num,mul_pow]; ring)

#print axioms lift_failure_fraction
end Antihydra

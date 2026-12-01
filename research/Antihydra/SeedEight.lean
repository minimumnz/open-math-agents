import Terminal
namespace Antihydra
theorem terminal_general (a : ℕ → ℕ) (init : a 0=8) (step : ∀ i, a (i+1)=3*a i/2) :
    switchCredit a 131072 = 32747 := by
  let s (i : ℕ) : State := (a i,switchCredit a i)
  have recurrence (i : ℕ) : s (i+1)=(3*(s i).1/2,(s i).2+switchCounter (s i).1) := by
    simp [s,step,switch_step]
  have beginState : s 0=(8,0) := by simp [s,switchCredit,init]
  have e := congrArg (fun v : State => v.2) (walk_spec switchCounter s recurrence (7+10) 0).1
  rw [←blocks_eq switchCounter switch_period 7 10,beginState] at e
  have both := checked_terminal
  simp only [Bool.and_eq_true,decide_eq_true_eq] at both
  have computed := both.2
  exact e.symm.trans computed

theorem seed_credit : switchCredit (orbit 8) 131072 = 32747 :=
  terminal_general _ rfl (fun _ => rfl)

open Finset
theorem seed_eight_lifts (k : ℕ) :
    (((range (2^k)).filter (fun q =>
      let a := orbit (8+2^131073*q)
      Even (a (131072+k)) ∧ 3*Nat.count (fun i => a i%4=3) (131072+k) <
        Nat.count (fun i => Odd (a i)) (131072+k))).card : ℚ) / 2^k ≤
      (31/32:ℚ)^k * (3/4:ℚ)^32747 := by
  apply (lift_failure_fraction 8 131072 k).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [massTerm,seed_credit]
  have h : marker (orbit 8 131072) ≤ 1 := by unfold marker; split <;> norm_num
  calc _ ≤ (4/3:ℚ)^(-(32747:ℤ)) * 1 :=
         mul_le_mul_of_nonneg_left h (by positivity)
       _ = _ := by rw [mul_one,zpow_neg]; change ((4/3:ℚ)^(32747:ℕ))⁻¹ = _
                   rw [←inv_pow,inv_div]
#print axioms seed_eight_lifts
end Antihydra

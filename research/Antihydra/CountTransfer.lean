import Finite
namespace Antihydra
open Finset

def credit (a : ℕ → ℕ) (n : ℕ) : ℤ :=
  2 * (Nat.count (fun i => Even (a i)) n : ℤ) - Nat.count (fun i => Odd (a i)) n

theorem credit_step (a : ℕ → ℕ) (n : ℕ) : credit a (n+1) =
    if a n%2=0 then credit a n+2 else credit a n-1 := by
  simp only [credit,Nat.count_succ,Nat.even_iff,Nat.odd_iff]
  split_ifs <;> push_cast <;> omega

theorem counts (a : ℕ → ℕ) (n : ℕ) (ok : 0 ≤ credit a n) :
    ((Ico 0 n).filter fun i => Odd (a i)).card ≤
    2*((Ico 0 n).filter fun i => Even (a i)).card := by
  rw [←range_eq_Ico, ←Nat.count_eq_card_filter_range, ←Nat.count_eq_card_filter_range]
  unfold credit at ok
  omega

def switchCredit (a : ℕ → ℕ) (n : ℕ) : ℤ :=
  3*(Nat.count (fun i => a i%4=3) n : ℤ) - Nat.count (fun i => Odd (a i)) n

theorem switch_step (a : ℕ → ℕ) (n : ℕ) :
    switchCredit a (n+1) = switchCredit a n + switchCounter (a n) := by
  simp only [switchCredit,switchCounter,Nat.count_succ,Nat.odd_iff]
  split_ifs <;> push_cast <;> omega

end Antihydra

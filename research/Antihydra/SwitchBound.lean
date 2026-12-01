import Blocks
import CountTransfer
namespace Antihydra
theorem switch_period (x q : ℕ) : switchCounter (x+4*q)=switchCounter x := by
  have a : (x+4*q)%4=x%4 := by omega
  have b : (x+4*q)%2=x%2 := by omega
  simp [switchCounter,a,b]

set_option maxHeartbeats 0 in
theorem switch_checked : (blocks switchCounter 7 10 (8,0)).2 = true := by decide +kernel

theorem switch_prefix (a : ℕ → ℕ) (initial : a 0=8) (step : ∀ i, a (i+1)=3*a i/2)
    (n : ℕ) (hn : n ≤ 131072) :
    Nat.count (fun i => Odd (a i)) n ≤ 3*Nat.count (fun i => a i%4=3) n := by
  let s (i : ℕ) : State := (a i,switchCredit a i)
  have recurrence (i : ℕ) : s (i+1) = (3*(s i).1/2,(s i).2+switchCounter (s i).1) := by
    simp [s,step,switch_step]
  have ok : (walk switchCounter (7+10) (s 0)).2=true := by
    rw [←blocks_eq switchCounter switch_period 7 10]
    simpa [s,switchCredit,initial] using switch_checked
  cases n with
  | zero => simp
  | succ n =>
    have h := (walk_spec switchCounter s recurrence (7+10) 0).2 ok (n+1) (by omega) (by simpa using hn)
    change 0 ≤ switchCredit a (n+1) at h
    unfold switchCredit at h
    omega
#print axioms switch_prefix
end Antihydra

import Blocks16
namespace Antihydra

def upperDelta (x : ℕ) : ℤ := 1-8*(if x%16=1 then 1 else 0)
def lowerDelta (x : ℕ) : ℤ := 16*(if x%8=2 then 1 else 0)+8*(if x%16=14 then 1 else 0)-1

theorem upperPeriod (x q : ℕ) : upperDelta (x+16*q)=upperDelta x := by
  simp [upperDelta,show (x+16*q)%16=x%16 by omega]
theorem lowerPeriod (x q : ℕ) : lowerDelta (x+16*q)=lowerDelta x := by
  simp [lowerDelta,show (x+16*q)%8=x%8 by omega,show (x+16*q)%16=x%16 by omega]

set_option maxHeartbeats 0 in
theorem upperChecked : (blocks16 upperDelta 7 10 (27,3)).2=true := by decide +kernel

set_option maxHeartbeats 0 in
theorem lowerChecked : (blocks16 lowerDelta 7 10 (27,13)).2=true := by decide +kernel

theorem certified_frequencies (a : ℕ → ℕ) (init : a 0=8) (step : ∀ i, a (i+1)=3*a i/2)
    (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 131075) :
    8*Nat.count (fun i => a i%16=1) n ≤ n ∧
    n ≤ 16*Nat.count (fun i => a i%8=2) n + 8*Nat.count (fun i => a i%16=14) n := by
  have a1 : a 1=12 := by simpa [init] using step 0
  have a2 : a 2=18 := by simpa [a1] using step 1
  have a3 : a 3=27 := by simpa [a2] using step 2
  let U (i : ℕ) : ℤ := (i:ℤ)-8*Nat.count (fun j => a j%16=1) i
  let L (i : ℕ) : ℤ := 16*(Nat.count (fun j => a j%8=2) i : ℤ)+8*Nat.count (fun j => a j%16=14) i-i
  have startU : U 3=3 := by norm_num [U,Nat.count_succ,init,a1,a2]
  have startL : L 3=13 := by norm_num [L,Nat.count_succ,init,a1,a2]
  have transfer (b : ℕ → ℤ) (d : ℕ → ℤ) (p : ∀ x q, d (x+16*q)=d x)
      (recurrence : ∀ i, b (i+1) = b i + d (a i)) (initial : 0≤b 3)
      (cert : (blocks16 d 7 10 (27,b 3)).2=true) : 0≤b n := by
    let s (i : ℕ) : State := (a i,b i)
    have steps (i : ℕ) : s (i+1)=(3*(s i).1/2,(s i).2+d (s i).1) := by simp [s,step,recurrence]
    by_cases early : n=3
    · simpa [early] using initial
    · apply (walk_spec d s steps (7+10) 3).2 _ n (by omega) (by simpa using hi)
      rw [←blocks16_eq d p 7 10]; simpa [s,a3] using cert
  have u : 0≤U n := by
    apply transfer U upperDelta upperPeriod _ (by omega) (by simpa [startU] using upperChecked)
    intro i
    simp only [U,upperDelta,Nat.count_succ,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_succ]
    ring
  have l : 0≤L n := by
    apply transfer L lowerDelta lowerPeriod _ (by omega) (by simpa [startL] using lowerChecked)
    intro i
    simp only [L,lowerDelta,Nat.count_succ,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_succ]
    ring
  dsimp only [U] at u
  dsimp only [L] at l
  omega
#print axioms certified_frequencies
end Antihydra

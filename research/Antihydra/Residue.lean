import CountTransfer
namespace Antihydra

def correction (x : ℕ) : ℤ :=
  if x%4=3 then -2 else if x%8=5 then -1 else 0

theorem residue_step (x : ℕ) : switchCounter x =
    2*(if x%8=2 then 1 else 0) + (if x%16=14 then 1 else 0) -
    (if x%16=1 then 1 else 0) + correction (3*x/2) - correction x := by
  obtain ⟨q,r,hr,rfl⟩ : ∃ q r : ℕ, r<16 ∧ x=16*q+r :=
    ⟨x/16,x%16,Nat.mod_lt _ (by decide),by omega⟩
  have h16 : (16*q+r)%16=r := by omega
  have h8 : (16*q+r)%8=r%8 := by omega
  have h4 : (16*q+r)%4=r%4 := by omega
  have h2 : (16*q+r)%2=r%2 := by omega
  have val : 3*(16*q+r)/2 = 24*q+3*r/2 := by omega
  have next8 : (3*(16*q+r)/2)%8=(3*r/2)%8 := by rw [val]; omega
  have next4 : (3*(16*q+r)/2)%4=(3*r/2)%4 := by rw [val]; omega
  simp only [switchCounter,correction,h16,h8,h4,h2,next8,next4]
  interval_cases r <;> decide

theorem residue_identity (a : ℕ → ℕ) (init : a 0=8) (step : ∀ i, a (i+1)=3*a i/2) (n : ℕ) :
    switchCredit a n = 2*(Nat.count (fun i => a i%8=2) n : ℤ) +
      Nat.count (fun i => a i%16=14) n - Nat.count (fun i => a i%16=1) n + correction (a n) := by
  induction n with
  | zero => simp [switchCredit,init,correction]
  | succ n ih =>
    rw [switch_step,ih,residue_step,step]
    simp only [Nat.count_succ,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    ring

theorem count_at_even (a : ℕ → ℕ) (init : a 0=8) (step : ∀ i, a (i+1)=3*a i/2)
    (n : ℕ) (he : Even (a n)) :
    (Nat.count (fun i => Odd (a i)) n ≤ 3*Nat.count (fun i => a i%4=3) n) ↔
    Nat.count (fun i => a i%16=1) n ≤ 2*Nat.count (fun i => a i%8=2) n +
      Nat.count (fun i => a i%16=14) n := by
  have e := Nat.even_iff.mp he
  have zero : correction (a n)=0 := by simp [correction,show a n%4≠3 by omega,show a n%8≠5 by omega]
  have h := residue_identity a init step n
  rw [zero] at h
  unfold switchCredit at h
  omega

#print axioms count_at_even
end Antihydra

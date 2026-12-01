import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2

-- Reduction BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set.R2.H2.R1 of step BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set.R2.H2
-- Credit: @minimumnz

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2_H2_R1

/-- Upper frequency of the residue class accounting for runs longer than three. -/
def H1 : Prop := ∀ a : ℕ → ℕ, a 0=8 → (∀ i, a (i+1)=3*a i/2) →
  ∀ n, 3 ≤ n → Even (a n) → 8*Nat.count (fun i => a i%16=1) n ≤ n

/-- Lower frequency of entrances into one- and two-term odd runs. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 0=8 → (∀ i, a (i+1)=3*a i/2) →
  ∀ n, 3 ≤ n → Even (a n) → n ≤ 16*Nat.count (fun i => a i%8=2) n +
    8*Nat.count (fun i => a i%16=14) n

theorem main : H1 → H2 → OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2.H2 := by
  intro upper lower a initial step n even
  by_cases large : 3 ≤ n
  · let switchCounter (x : ℕ) : ℤ := if x%4=3 then 2 else if x%2=1 then -1 else 0
    let correction (x : ℕ) : ℤ := if x%4=3 then -2 else if x%8=5 then -1 else 0
    have local_identity (x : ℕ) : switchCounter x =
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
    have identity (k : ℕ) :
        3*(Nat.count (fun i => a i%4=3) k : ℤ) - Nat.count (fun i => Odd (a i)) k =
        2*(Nat.count (fun i => a i%8=2) k : ℤ) + Nat.count (fun i => a i%16=14) k -
          Nat.count (fun i => a i%16=1) k + correction (a k) := by
      induction k with
      | zero => norm_num [initial,correction]
      | succ k ih =>
        have increment : (3:ℤ)*(if a k%4=3 then 1 else 0) -
            (if Odd (a k) then 1 else 0) = switchCounter (a k) := by
          simp only [switchCounter,Nat.odd_iff]
          split_ifs <;> omega
        simp only [Nat.count_succ,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,step k]
        linear_combination ih + increment + local_identity (a k)
    have e := Nat.even_iff.mp even
    have z : correction (a n)=0 := by
      simp [correction,show a n%4≠3 by omega,show a n%8≠5 by omega]
    have eq := identity n
    rw [z] at eq
    have := upper a initial step n large even
    have := lower a initial step n large even
    omega
  · have a1 : a 1=12 := by simpa [initial] using step 0
    have small : n ≤ 2 := by omega
    interval_cases n <;> norm_num [Nat.count_succ,initial,a1,Nat.odd_iff]

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2_H2_R1

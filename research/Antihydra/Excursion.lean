import CountTransfer

namespace Antihydra

/-- An odd run of length r+1 contains r losses and then exactly one gain. -/
theorem odd_run (a : ℕ → ℕ) (step : ∀ i, a (i+1)=3*a i/2)
    (r t u : ℕ) (odd : Odd u) (start : a t=1+2^(r+1)*u) :
    a (t+(r+1)) = 1+3^(r+1)*u ∧
    (∀ i, i ≤ r → Odd (a (t+i))) ∧
    switchCredit a (t+(r+1)) = switchCredit a t + 2 - r := by
  induction r generalizing t u with
  | zero =>
    have hu := Nat.odd_iff.mp odd
    have h : a t%4 = 3 := by rw [start]; simp; omega
    have one : a (t+1) = 1+3*u := by rw [step,start]; simp; omega
    refine ⟨by simpa using one,?_,?_⟩
    · intro i hi
      have : i=0 := by omega
      simp [this,start]
    · simp [switch_step,switchCounter,h]
  | succ r ih =>
    have shape : a t = 1+4*(2^r*u) := by rw [start]; ring
    have next : a (t+1) = 1+2^(r+1)*(3*u) := by
      rw [step,shape,pow_succ]
      have : 3*(1+4*(2^r*u)) = 2*(1+(2^r*2)*(3*u))+1 := by ring
      omega
    obtain ⟨endval,all,change⟩ := ih (t+1) (3*u) ((by decide : Odd 3).mul odd) next
    have idx : t+(r+1+1)=t+1+(r+1) := by omega
    rw [idx]
    refine ⟨by rw [endval]; ring,?_,?_⟩
    · intro i hi
      cases i with
      | zero => rw [Nat.add_zero,Nat.odd_iff,shape]; omega
      | succ i => rw [show t+(i+1)=t+1+i by omega]; exact all i (by omega)
    · have s : switchCounter (a t) = -1 := by
        have h4 : a t%4=1 := by rw [shape]; omega
        have h2 : a t%2=1 := by omega
        simp [switchCounter,h4,h2]
      rw [change,switch_step,s]
      push_cast
      ring

theorem even_run (a : ℕ → ℕ) (step : ∀ i, a (i+1)=3*a i/2)
    (r t u : ℕ) (start : a t=2^r*u) :
    a (t+r) = 3^r*u ∧ ∀ i, i ≤ r → switchCredit a (t+i)=switchCredit a t := by
  induction r generalizing t u with
  | zero => simpa using start
  | succ r ih =>
    have shape : a t=2*(2^r*u) := by rw [start]; ring
    have next : a (t+1)=2^r*(3*u) := by
      rw [step,shape,show 3*(2*(2^r*u))=(2^r*(3*u))*2 by ring,Nat.mul_div_cancel]
      decide
    obtain ⟨endval,all⟩ := ih (t+1) (3*u) next
    refine ⟨by rw [show t+(r+1)=t+1+r by omega,endval]; ring,?_⟩
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      rw [show t+(i+1)=t+1+i by omega,all i (by omega),switch_step]
      have h2 : a t%2=0 := by rw [shape]; omega
      have h4 : a t%4≠3 := by omega
      simp [switchCounter,h4,h2]

#print axioms odd_run
#print axioms even_run
end Antihydra

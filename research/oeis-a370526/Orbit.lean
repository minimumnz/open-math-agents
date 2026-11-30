import Itinerary
namespace ThreeFree
open OMA.S_oeis_a370526

def lengthSteps : List Letter → ℕ
  | [] => 0
  | l::w => (if l.1 then 2 else 1) + lengthSteps w

def endpoint : List Letter → ℕ → ℕ → ℕ × ℕ
  | [],x,y => (x,y)
  | l::w,x,y => endpoint w (first l.1 x y) (remove3 (numerator l.1 x y))

theorem shift_b (x y j i : ℕ) : b (b x y j) (b x y (j+1)) i = b x y (j+i) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [b]
  | one => simp [b]
  | more k h0 h1 => simp only [b, h0, h1]; rfl

/-- Following a residue word gives exactly the values at the corresponding
indices of the sequence in the original registry statement. -/
theorem endpoint_eq (w : List Letter) {x y : ℕ} (f : follows w x y) :
    endpoint w x y = (b x y (lengthSteps w),b x y (lengthSteps w+1)) := by
  induction w generalizing x y with
  | nil => rfl
  | cons l w ih =>
    have eq := ih f.2.2.2
    rw [endpoint,eq]
    let j := if l.1 then 2 else 1
    have inputs : first l.1 x y = b x y j ∧ remove3 (numerator l.1 x y) = b x y (j+1) := by
      cases e : l.1
      · simp [j,e,first,numerator,b]
      · have nd := f.2.1.mp e
        have fix : remove3 (x+y)=x+y := by simp [remove3,padicValNat.eq_zero_of_not_dvd nd]
        simp [j,e,first,numerator,b,fix,two_mul]; congr 1; omega
    rw [inputs.1,inputs.2,shift_b,shift_b]
    rfl

theorem steps_le (w : List Letter) : lengthSteps w ≤ 2*w.length := by
  induction w with
  | nil => decide
  | cons l w ih =>
    simp only [lengthSteps,List.length_cons]
    split <;> omega

end ThreeFree

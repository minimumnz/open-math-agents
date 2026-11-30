import Mathlib

/-! The bounds are integer multiples of 10^(-240). The paired recurrence
rounds down and up, enclosing exp(h-c) at each step provided the initial
interval encloses exp(-c) and the multiplier interval encloses exp(1).
At each offset the integer parts agree. The remaining integer comparison
excludes the only candidate from its half-integer window. -/
namespace AddSquare.Certificate

def scale : ℕ := 10^240
def alphaLower : ℕ := 3777726305470258841484335884592951341946798103553134530786877689728216856804553647000396228318415237300105489500171955251815837790167413469133174663672148689241627180325962892953698880518971171741262607758371318717578581903581652408658220125
def eLower : ℕ := 2718281828459045235360287471352662497757247093699959574966967627724076630353547594571382178525166427427466391932003059921817413596629043572900334295260595630738132328627943490763233829880753195251019011573834187930702154089149934884167509244

def check : ℕ → ℕ → ℕ → Bool
  | 0, l, _ => decide ((10^200+1)*scale < l)
  | k+1, l, u =>
    let n := l/scale
    decide (n = u/scale ∧ 2 ≤ n ∧
      (6*n*u < scale*(6*n^2+3*n-2) ∨ 2*n^2*scale ≤ l*(2*n-1))) &&
      check k (l*eLower/scale) ((u*(eLower+1)+scale-1)/scale)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem finite_integer_certificate :
    alphaLower+1 < 2*eLower ∧ check 460 alphaLower (alphaLower+1) = true := by
  constructor <;> decide

end AddSquare.Certificate

#print axioms AddSquare.Certificate.finite_integer_certificate

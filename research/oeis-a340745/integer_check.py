"""Generate the exact integer portion of the finite certificate for the Lean kernel."""
from certificate import D,down,up,expbound
from pathlib import Path
L,U=[D(s.split()[-1]) for s in Path('cert80.log').read_text().splitlines()[:2]]
scale=10**240

def endpoints(lo,hi):
    return int(down.multiply(expbound(lo,down),scale)),int(up.multiply(expbound(hi,up),scale))+1

a,b=endpoints(U.copy_negate(),L.copy_negate())
elo,ehi=endpoints(D(1),D(1))
assert b-a==1 and ehi-elo==1 and b<2*elo

out=f'''import Mathlib

/-! The bounds are integer multiples of 10^(-240). The paired recurrence
rounds down and up, enclosing exp(h-c) at each step provided the initial
interval encloses exp(-c) and the multiplier interval encloses exp(1).
At each offset the integer parts agree. The remaining integer comparison
excludes the only candidate from its half-integer window. -/
namespace AddSquare.Certificate

def scale : ℕ := 10^240
def alphaLower : ℕ := {a}
def eLower : ℕ := {elo}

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
'''
Path('IntegerCertificate.lean').write_text(out)

import CountTransfer

namespace Antihydra
def orbit (x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => 3*orbit x i/2

theorem orbit_shift (x q n : ℕ) : orbit (x+2^n*q) n = orbit x n+3^n*q := by
  induction n generalizing q with
  | zero => simp [orbit]
  | succ n ih =>
    simp only [orbit,pow_succ]
    rw [show 2^n*2*q=2^n*(2*q) by ring, ih]
    rw [show 3*(orbit x n+3^n*(2*q))=3*orbit x n+(3^n*3*q)*2 by ring]
    omega

theorem credit_shift (x q n : ℕ) :
    switchCredit (orbit (x+2^(n+1)*q)) n = switchCredit (orbit x) n := by
  induction n generalizing q with
  | zero => simp [switchCredit]
  | succ n ih =>
    rw [switch_step,switch_step (orbit x)]
    have shift : 2^(n+1+1)*q=2^(n+1)*(2*q) := by ring
    rw [shift,ih]
    have val : orbit (x+2^(n+1)*(2*q)) n=orbit x n+4*(3^n*q) := by
      rw [show 2^(n+1)*(2*q)=2^n*(4*q) by ring,orbit_shift]
      ring
    rw [val]
    simp [switchCounter,show (orbit x n+4*(3^n*q))%4=orbit x n%4 by omega,
      show (orbit x n+4*(3^n*q))%2=orbit x n%2 by omega]

def marker (x : ℕ) : ℚ := if x%2=0 then 1 else 15/16

/-- Two equally likely next parities contract the weighted exponential moment. -/
theorem two_lifts (y z : ℕ) (hz : Odd z) :
    (4/3:ℚ)^(-switchCounter y) * marker (3*y/2) +
      (4/3:ℚ)^(-switchCounter (y+2*z)) * marker (3*(y+2*z)/2) ≤ 31/16 * marker y := by
  obtain ⟨k,hk⟩ := hz
  obtain ⟨q,r,hr,rfl⟩ : ∃ q r : ℕ, r<4 ∧ y=4*q+r :=
    ⟨y/4,y%4,Nat.mod_lt _ (by decide),by omega⟩
  have m : (4*q+r)%4=r := by omega
  have p : (4*q+r)%2=r%2 := by omega
  have other : (4*q+r+2*z)%4=(r+2)%4 := by omega
  have same : (4*q+r+2*z)%2=r%2 := by omega
  have left : 3*(4*q+r)/2=6*q+3*r/2 := by omega
  have right : 3*(4*q+r+2*z)/2=6*q+3*z+3*r/2 := by omega
  have next : (6*q+3*z+3*r/2)%2=(3*r/2+1)%2 := by omega
  have before : (6*q+3*r/2)%2=(3*r/2)%2 := by omega
  simp only [switchCounter,marker,m,p,other,same,left,right,next,before]
  interval_cases r <;> norm_num

open Finset

noncomputable def massTerm (n x : ℕ) : ℚ :=
  (4/3:ℚ)^(-switchCredit (orbit x) n) * marker (orbit x n)

theorem term_pair (n x : ℕ) :
    massTerm (n+1) x + massTerm (n+1) (x+2^(n+1)) ≤ 31/16*massTerm n x := by
  let y := orbit x n
  have shift : orbit (x+2^(n+1)) n = y+2*3^n := by
    rw [show 2^(n+1)=2^n*2 by ring,orbit_shift]; dsimp [y]; ring
  have credit := credit_shift x 1 n
  simp only [mul_one] at credit
  simp only [massTerm,switch_step,orbit,shift,credit,neg_add_rev,
    zpow_add₀ (by norm_num : (4/3:ℚ)≠0)]
  have pair := two_lifts y (3^n) ((by decide : Odd 3).pow)
  have pos : 0 ≤ (4/3:ℚ)^(-switchCredit (orbit x) n) := by positivity
  dsimp only [y] at *
  nlinarith only [mul_nonneg pos (sub_nonneg.mpr pair)]

#print axioms term_pair
end Antihydra

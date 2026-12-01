import Finite
namespace Antihydra

/-- The low bits determine all increments in a block16. The high part advances by
the exact factor (3/2)^m during its m steps. -/
theorem walk_shift16 (d : ℕ → ℤ) (period : ∀ x q, d (x+16*q) = d x)
    (j : ℕ) (x q : ℕ) (b : ℤ) :
    walk d j (x + 16*2^(2^j)*q,b) =
      let z := walk d j (x,b)
      ((z.1.1 + 16*3^(2^j)*q,z.1.2),z.2) := by
  induction j generalizing x q b with
  | zero =>
    simp only [walk,pow_zero,pow_one]
    rw [show x+16*2*q=x+16*(2*q) by ring,period]
    congr 3 <;> omega
  | succ j ih =>
    let m := 2^j
    have two : 2^(j+1)=m+m := by dsimp [m]; rw [pow_succ]; omega
    rw [two, pow_add, pow_add]
    change walk d (j+1) (x+16*(2^m*2^m)*q,b) = _
    rw [show 16*(2^m*2^m)*q=16*2^m*(2^m*q) by ring]
    simp only [walk]
    rw [ih x (2^m*q) b]
    simp only
    rw [show 16*3^(2^j)*(2^m*q)=16*2^(2^j)*(3^m*q) by dsimp [m]; ring]
    rw [ih]
    simp only
    rw [show 16*3^(2^j)*(3^m*q) = 16*(3^m*3^m)*q by dsimp [m]; ring]

def block16 (d : ℕ → ℤ) (j : ℕ) (s : State) : State × Bool :=
  let modulus := 16*2^(2^j)
  let z := walk d j (s.1%modulus,s.2)
  ((z.1.1 + 16*3^(2^j)*(s.1/modulus), z.1.2),z.2)

theorem block16_eq (d : ℕ → ℤ) (period : ∀ x q, d (x+16*q)=d x)
    (j : ℕ) (s : State) : block16 d j s = walk d j s := by
  obtain ⟨x,b⟩ := s
  let M := 16*2^(2^j)
  have h := walk_shift16 d period j (x%M) (x/M) b
  rw [show x%M+16*2^(2^j)*(x/M)=x from Nat.mod_add_div x M] at h
  exact h.symm

def blocks16 (d : ℕ → ℤ) (j : ℕ) : ℕ → State → State × Bool
  | 0, s => block16 d j s
  | n+1, s =>
    let (t,a) := blocks16 d j n s
    let (u,b) := blocks16 d j n t
    (u,a && b)

theorem blocks16_eq (d : ℕ → ℤ) (period : ∀ x q, d (x+16*q)=d x)
    (j n : ℕ) (s : State) : blocks16 d j n s = walk d (j+n) s := by
  induction n generalizing s with
  | zero => exact block16_eq d period j s
  | succ n ih => simp only [blocks16, walk, ih]; rfl

#print axioms blocks16_eq
end Antihydra

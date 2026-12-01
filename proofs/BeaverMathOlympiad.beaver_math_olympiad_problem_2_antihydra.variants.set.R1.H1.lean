import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R1

/-! The low bits certify each block of 128 consecutive parity steps. The high part of the orbit advances by an exact integer multiple of a power of three. -/


namespace Antihydra
abbrev State := ℕ × ℤ

def walk (delta : ℕ → ℤ) : ℕ → State → State × Bool
  | 0, (x,b) => ((3*x/2, b+delta x), decide (0 ≤ b+delta x))
  | j+1, s =>
    let (t, a) := walk delta j s
    let (u, b) := walk delta j t
    (u, a && b)

theorem walk_spec (delta : ℕ → ℤ) (s : ℕ → State)
    (step : ∀ i, s (i+1) = (3*(s i).1/2, (s i).2+delta (s i).1))
    (j i : ℕ) :
    (walk delta j (s i)).1 = s (i+2^j) ∧
    ((walk delta j (s i)).2 = true → ∀ k, i < k → k ≤ i+2^j → 0 ≤ (s k).2) := by
  induction j generalizing i with
  | zero =>
    simp only [walk,pow_zero,step i,decide_eq_true_eq]
    refine ⟨trivial,fun h k lo hi => ?_⟩
    have : k = i+1 := by omega
    simpa [this,step i] using h
  | succ j ih =>
    obtain ⟨first,left⟩ := ih i
    obtain ⟨second,right⟩ := ih (i+2^j)
    simp only [walk,first,Bool.and_eq_true,pow_succ]
    rw [show i + 2^j * 2 = i+2^j+2^j by omega]
    refine ⟨second,fun h k hk htop => ?_⟩
    by_cases mid : k ≤ i+2^j
    · exact left h.1 k hk mid
    · exact right h.2 k (by omega) htop

def counter (x : ℕ) : ℤ := if x%2=0 then 2 else -1

end Antihydra

namespace Antihydra

/-- The low bits determine all increments in a block. The high part advances by
the exact factor (3/2)^m during its m steps. -/
theorem walk_shift (d : ℕ → ℤ) (period : ∀ x q, d (x+4*q) = d x)
    (j : ℕ) (x q : ℕ) (b : ℤ) :
    walk d j (x + 4*2^(2^j)*q,b) =
      let z := walk d j (x,b)
      ((z.1.1 + 4*3^(2^j)*q,z.1.2),z.2) := by
  induction j generalizing x q b with
  | zero =>
    simp only [walk,pow_zero,pow_one]
    rw [show x+4*2*q=x+4*(2*q) by ring,period]
    congr 3 <;> omega
  | succ j ih =>
    let m := 2^j
    have two : 2^(j+1)=m+m := by dsimp [m]; rw [pow_succ]; omega
    rw [two, pow_add, pow_add]
    change walk d (j+1) (x+4*(2^m*2^m)*q,b) = _
    rw [show 4*(2^m*2^m)*q=4*2^m*(2^m*q) by ring]
    simp only [walk]
    rw [ih x (2^m*q) b]
    simp only
    rw [show 4*3^(2^j)*(2^m*q)=4*2^(2^j)*(3^m*q) by dsimp [m]; ring]
    rw [ih]
    simp only
    rw [show 4*3^(2^j)*(3^m*q) = 4*(3^m*3^m)*q by dsimp [m]; ring]

def block (d : ℕ → ℤ) (j : ℕ) (s : State) : State × Bool :=
  let modulus := 4*2^(2^j)
  let z := walk d j (s.1%modulus,s.2)
  ((z.1.1 + 4*3^(2^j)*(s.1/modulus), z.1.2),z.2)

theorem block_eq (d : ℕ → ℤ) (period : ∀ x q, d (x+4*q)=d x)
    (j : ℕ) (s : State) : block d j s = walk d j s := by
  obtain ⟨x,b⟩ := s
  let M := 4*2^(2^j)
  have h := walk_shift d period j (x%M) (x/M) b
  rw [show x%M+4*2^(2^j)*(x/M)=x from Nat.mod_add_div x M] at h
  exact h.symm

def blocks (d : ℕ → ℤ) (j : ℕ) : ℕ → State → State × Bool
  | 0, s => block d j s
  | n+1, s =>
    let (t,a) := blocks d j n s
    let (u,b) := blocks d j n t
    (u,a && b)

theorem blocks_eq (d : ℕ → ℤ) (period : ∀ x q, d (x+4*q)=d x)
    (j n : ℕ) (s : State) : blocks d j n s = walk d (j+n) s := by
  induction n generalizing s with
  | zero => exact block_eq d period j s
  | succ n ih => simp only [blocks, walk, ih]; rfl

end Antihydra

namespace Antihydra
theorem counter_period (x q : ℕ) : counter (x+4*q) = counter x := by
  have h : (x+4*q)%2=x%2 := by omega
  simp only [counter,h]

set_option maxHeartbeats 0 in
theorem block_prefix : (blocks counter 7 10 (8,0)).2 = true := by decide +kernel

theorem walk_checked : (walk counter 17 (8,0)).2 = true := by
  change (walk counter (7+10) (8,0)).2 = true
  rw [←blocks_eq counter counter_period 7 10]
  exact block_prefix

end Antihydra

namespace Antihydra
theorem valid (a : ℕ → ℕ) (b : ℕ → ℤ) (initial : a 0 = 8) (start : b 0 = 0)
    (step : ∀ n, a (n+1) = 3*a n/2)
    (update : ∀ n, b (n+1) = if a n%2=0 then b n+2 else b n-1)
    (n : ℕ) (hn : n ≤ 131072) : 0 ≤ b n := by
  let s (i : ℕ) : State := (a i,b i)
  have recurrence (i : ℕ) : s (i+1) = (3*(s i).1/2,(s i).2+counter (s i).1)  := by
    simp only [s,step,update,counter]
    split <;> simp [sub_eq_add_neg]
  cases n with
  | zero => simp [start]
  | succ n =>
    apply (walk_spec counter s recurrence 17 0).2 _ (n+1) (by omega) (by simpa using hn)
    simpa [s,initial,start] using walk_checked

end Antihydra

namespace Antihydra
open Finset

def credit (a : ℕ → ℕ) (n : ℕ) : ℤ :=
  2 * (Nat.count (fun i => Even (a i)) n : ℤ) - Nat.count (fun i => Odd (a i)) n

theorem credit_step (a : ℕ → ℕ) (n : ℕ) : credit a (n+1) =
    if a n%2=0 then credit a n+2 else credit a n-1 := by
  simp only [credit,Nat.count_succ,Nat.even_iff,Nat.odd_iff]
  split_ifs <;> push_cast <;> omega

theorem counts (a : ℕ → ℕ) (n : ℕ) (ok : 0 ≤ credit a n) :
    ((Ico 0 n).filter fun i => Odd (a i)).card ≤
    2*((Ico 0 n).filter fun i => Even (a i)).card := by
  rw [←range_eq_Ico, ←Nat.count_eq_card_filter_range, ←Nat.count_eq_card_filter_range]
  unfold credit at ok
  omega

end Antihydra

open Antihydra in
theorem OMA.solution : OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R1.H1 := by
  intro a initial step n limit
  exact counts a n (valid a (credit a) initial (by simp [credit]) step (credit_step a) n (by omega))

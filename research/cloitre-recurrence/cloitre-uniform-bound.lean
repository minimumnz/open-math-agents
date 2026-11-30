import Mathlib
namespace OMA.S_oeis_a072105

def cSeq (x : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => x
  | n + 2 =>
    let prev := cSeq x (n + 1)
    if Even prev then prev / 2 + (n + 1 : ℤ) else 2 * prev - (n + 1 : ℤ)

end OMA.S_oeis_a072105

namespace CloitreBound
open OMA.S_oeis_a072105

def cap (t r : ℤ) : ℤ :=
  if t=0 then (if r=0 then 244 else if r=1 then 496 else if r=2 then 244 else 784)
  else if t=1 then (if r=0 then 832 else if r=1 then 340 else if r=2 then 544 else 205)
  else if t=2 then (if r=0 then 352 else if r=1 then 352 else if r=2 then 352 else 640)
  else (if r=0 then 400 else if r=1 then 448 else if r=2 then 688 else 232)

def jump (k z : ℤ) : ℤ :=
  if z%4=0 then z/4+3*k+1 else if z%4=2 then z+2*k-1 else z+k+1

theorem next_step (x : ℤ) (n : ℕ) (hn : 0<n) :
    cSeq x (n+1) = if cSeq x n % 2 = 0 then cSeq x n / 2+n else 2*cSeq x n-n := by
  cases n with
  | zero => omega
  | succ n => simp [cSeq,Int.even_iff,Nat.cast_add,Nat.cast_one]

theorem pair_step (x : ℤ) (k : ℕ) (hk : 0<k) :
    cSeq x (2*(k+1)) = jump k (cSeq x (2*k)) := by
  rw [show 2*(k+1)=(2*k+1)+1 by omega,next_step _ _ (by omega),next_step _ _ (by omega)]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,jump]
  split_ifs <;> omega

set_option maxHeartbeats 900000 in
theorem cap_step (k z e : ℤ) (hk : 0≤k) (he : 0≤e)
    (h : 48*z≤cap (k%4) (z%4)*k+e) :
    48*jump k z ≤ cap ((k+1)%4) (jump k z%4)*(k+1)+e := by
  have ht0 : 0≤k%4 := Int.emod_nonneg _ (by decide)
  have ht4 : k%4<4 := Int.emod_lt_of_pos _ (by decide)
  have hr0 : 0≤z%4 := Int.emod_nonneg _ (by decide)
  have hr4 : z%4<4 := Int.emod_lt_of_pos _ (by decide)
  have tk := (Int.mod_modEq k 4).symm
  have zr := (Int.mod_modEq z 4).symm
  have tnext : (k+1)%4=(k%4+1)%4 := tk.add (Int.ModEq.refl 1)
  have rOdd : (z+k+1)%4=(z%4+k%4+1)%4 := (zr.add tk).add (Int.ModEq.refl 1)
  have rTwo : (z+2*k-1)%4=(z%4+2*(k%4)-1)%4 :=
    (zr.add ((Int.ModEq.refl 2).mul tk)).sub (Int.ModEq.refl 1)
  rw [tnext]
  generalize ht : k%4=t at h ht0 ht4 rOdd rTwo ⊢
  generalize hr : z%4=r at h hr0 hr4 rOdd rTwo
  interval_cases t <;> interval_cases r <;>
    simp only [cap,jump,hr,Int.reduceAdd,Int.reduceMul,Int.reduceSub,Int.reduceMod,Int.reduceEq,
      if_true,if_false] at h rOdd rTwo ⊢ <;>
    simp (config := { failIfUnchanged := false }) only [rOdd,rTwo,Int.reduceEq,if_true,if_false] <;>
    first | omega | split_ifs <;> omega

theorem cap_iter (x : ℤ) (e : ℤ) (he : 0≤e)
    (h : 48*cSeq x 2 ≤cap 1 ((cSeq x 2)%4)+e) (k : ℕ) (hk : 0<k) :
    48*cSeq x (2*k) ≤cap ((k:ℤ)%4) ((cSeq x (2*k))%4)*k+e := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k=0
    · subst k; simpa using h
    · have kp : 0<k := by omega
      rw [pair_step x k kp]
      push_cast
      exact cap_step k _ e (by positivity) he (ih kp)

theorem three_upper (n : ℕ) (hn : 0<n) : 3*cSeq 3 n ≤ 46*(n:ℤ) := by
  have start : 48*cSeq 3 2 ≤ cap 1 ((cSeq 3 2)%4)+0 := by decide
  let k := n/2
  by_cases hk : k=0
  · have : n=1 := by dsimp [k] at hk; omega
    subst n; decide
  have kp : 0<k := by omega
  have h := cap_iter 3 0 (by decide) start k kp
  have ht0 : 0≤(k:ℤ)%4 := Int.emod_nonneg _ (by decide)
  have ht4 : (k:ℤ)%4<4 := Int.emod_lt_of_pos _ (by decide)
  have hr0 : 0≤cSeq 3 (2*k)%4 := Int.emod_nonneg _ (by decide)
  have hr4 : cSeq 3 (2*k)%4<4 := Int.emod_lt_of_pos _ (by decide)
  by_cases evenN : n=2*k
  · rw [evenN]; push_cast
    unfold cap at h
    split_ifs at h <;> omega
  · have oddN : n=2*k+1 := by dsimp [k] at *; omega
    rw [oddN,next_step _ _ (by omega)]
    push_cast
    unfold cap at h
    split_ifs at * <;> omega

end CloitreBound

#print axioms CloitreBound.three_upper

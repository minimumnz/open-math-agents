import BSDReflectedCusps
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! A terminating integer algorithm for the level-32 primitive at every rational cusp.
The denominator strictly decreases after a nearest-integer step and an inversion. -/
namespace BSDCuspEvaluator
open BSDReflectedCusps OMABL Complex

def J : GaussianInt := ⟨0,1⟩
def turn (k : ℤ) : GaussianInt := J^(k%4).toNat

@[simp] theorem coe_J : (J:ℂ)=I := by simp [J,GaussianInt.toComplex_def']
private theorem quarter (r : ℚ) : value (r+1/4)=I*value r := by
  exact BSDCuspAction.unique (good _) (by simpa [BSDCuspAction.Good] using leadB_good_add_quarter leadB_c_supp (good r))

private theorem turn_value (r : ℚ) (k : ℤ) : value (r+(k:ℚ)/4)=(turn k:ℂ)*value r := by
  have split : r+(k:ℚ)/4=(r+((k%4:ℤ):ℚ)/4)+((k/4:ℤ):ℚ) := by
    have h : (k:ℚ)=((k%4:ℤ):ℚ)+4*((k/4:ℤ):ℚ) := by exact_mod_cast (by omega : k=k%4+4*(k/4))
    linear_combination h/4
  rw [split,periodic]; unfold turn
  generalize hh : k%4=d
  have lo : 0≤d := by omega
  have hi : d<4 := by omega
  interval_cases d
  · simp
  · simpa using quarter r
  · rw [show r+(2:ℤ)/4=(r+1/4)+1/4 by norm_num; ring,quarter,quarter]
    simp [← mul_assoc,I_mul_I,I_sq]
  · rw [show r+(3:ℤ)/4=((r+1/4)+1/4)+1/4 by norm_num; ring,quarter,quarter,quarter]
    simp [← mul_assoc,I_mul_I,pow_succ]

private theorem inverse {r s : ℚ} (hr : r≠0) (hs : 32*r*s= -1) : value r=1-value s := by
  have h : -(1:ℝ)/(32*(r:ℝ))=(s:ℝ) := by
    field_simp [show (r:ℝ)≠0 by exact_mod_cast hr]
    have he : 32*(r:ℝ)*(s:ℝ)= -1 := by exact_mod_cast hs
    linear_combination -he
  apply BSDCuspAction.unique (good r)
  apply leadB_good_inv leadB_c_bound leadB_kappa_pos leadB_kappa_sq leadB_c_FE (by exact_mod_cast hr)
  rw [h]; exact good s

private theorem neg_eighth : value (-(1:ℚ)/8)=1-I := by
  have hi := quarter 0
  simp only [zero_add,value_zero,mul_one] at hi
  rw [inverse (s:=1/4) (by norm_num) (by norm_num),hi]

def evaluatePair : ℕ → ℤ → ℕ → GaussianInt
  | 0, _, _ => 0
  | fuel+1, x, n =>
    let k := (2*x+n)/(2*n)
    let b := x-k*n
    turn k * (if b=0 then 1 else if 2*b= -(n:ℤ) then 1-J
      else 1-evaluatePair fuel (if b<0 then n else -(n:ℤ)) (2*b.natAbs))

theorem pair_correct (fuel : ℕ) (x : ℤ) (n : ℕ) (hn : 0<n) (hf : n≤fuel) :
    (evaluatePair fuel x n:ℂ)=value ((x:ℚ)/n/4) := by
  induction fuel generalizing x n with
  | zero => omega
  | succ fuel ih =>
    let k : ℤ := (2*x+n)/(2*n)
    let b : ℤ := x-k*n
    have lo : -(n:ℤ)≤2*b := by
      have H := Int.ediv_mul_le (2*x+n) (b:=2*(n:ℤ)) (by omega)
      dsimp [b,k]; linarith
    have hi : 2*b<(n:ℤ) := by
      have H := Int.lt_ediv_add_one_mul_self (2*x+n) (b:=2*(n:ℤ)) (by omega)
      dsimp [b,k]; linarith
    have hnq : (n:ℚ)≠0 := by exact_mod_cast hn.ne'
    have hb : x=b+k*n := by dsimp [b]; ring
    have hrat : (x:ℚ)/n/4=(b:ℚ)/n/4+(k:ℚ)/4 := by
      rw [show (x:ℚ)=(b:ℚ)+k*n by exact_mod_cast hb]; field_simp
    rw [hrat,turn_value,evaluatePair]
    change (((turn k)*(if b=0 then 1 else if 2*b= -(n:ℤ) then 1-J else
      1-evaluatePair fuel (if b<0 then n else -(n:ℤ)) (2*b.natAbs)):GaussianInt):ℂ)=_
    rw [GaussianInt.toComplex_mul]
    congr 1
    by_cases hb0 : b=0
    · rw [if_pos hb0]; simp [hb0]
    rw [if_neg hb0]
    by_cases ht : 2*b= -(n:ℤ)
    · rw [if_pos ht]
      have hh : (b:ℚ)/n/4= -1/8 := by
        have ht' : 2*(b:ℚ)= -(n:ℚ) := by exact_mod_cast ht
        field_simp; linear_combination 4*ht'
      simp [hh,neg_eighth]
    · rw [if_neg ht]
      have hden : 0<2*b.natAbs := by omega
      have hlt : 2*b.natAbs≤fuel := by omega
      rw [GaussianInt.toComplex_sub,GaussianInt.toComplex_one,ih _ _ hden hlt]
      apply Eq.symm
      apply inverse (by exact div_ne_zero (div_ne_zero (by exact_mod_cast hb0) hnq) (by norm_num))
      split_ifs with hn'
      · have h : ((b.natAbs:ℕ):ℚ)= -(b:ℚ) := by
          have hh := congrArg (Int.cast : ℤ → ℚ) (show (b.natAbs:ℤ)= -b by omega)
          simpa only [Int.cast_natCast,Int.cast_neg] using hh
        push_cast; rw [h]; field_simp [hnq,show (b:ℚ)≠0 by exact_mod_cast hb0]; ring
      · have h : ((b.natAbs:ℕ):ℚ)=(b:ℚ) := by
          have hh := congrArg (Int.cast : ℤ → ℚ) (show (b.natAbs:ℤ)=b by omega)
          simpa only [Int.cast_natCast] using hh
        push_cast; rw [h]; field_simp [hnq,show (b:ℚ)≠0 by exact_mod_cast hb0]; ring

def evaluate (r : ℚ) : GaussianInt := evaluatePair r.den (4*r.num) r.den

theorem correct (r : ℚ) : (evaluate r:ℂ)=value r := by
  rw [evaluate,pair_correct _ _ _ r.den_pos (le_refl _)]
  congr 1
  conv_rhs => rw [← Rat.num_div_den r]
  push_cast; ring

end BSDCuspEvaluator

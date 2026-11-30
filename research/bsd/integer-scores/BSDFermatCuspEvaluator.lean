import BSDFermatThirdPeriods

/-! A terminating exact evaluator for every rational cusp of the Fermat cubic. -/
namespace BSDFermatCuspEvaluator
open BSDFermatThirdPeriods

private def shift (k : ℤ) (rest : List Move) : List Move :=
  List.replicate k.natAbs (if k<0 then .minus else .plus) ++ rest

private theorem repeat_plus (n : ℕ) (rest : List Move) :
    (run (List.replicate n .plus ++ rest)).point=(run rest).point+(n:ℚ)/3 := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ,List.cons_append,run,move,ih,Nat.cast_succ]; ring

private theorem repeat_minus (n : ℕ) (rest : List Move) :
    (run (List.replicate n .minus ++ rest)).point=(run rest).point-(n:ℚ)/3 := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ,List.cons_append,run,move,ih,Nat.cast_succ]; ring

private theorem shift_point (k : ℤ) (rest : List Move) :
    (run (shift k rest)).point=(run rest).point+(k:ℚ)/3 := by
  unfold shift
  split_ifs with hk
  · rw [repeat_minus]; have e : (k.natAbs:ℤ)= -k := by omega
    have h : (k.natAbs:ℚ) = -(k:ℚ) := by simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (Int.cast : ℤ → ℚ) e
    rw [h]; ring
  · rw [repeat_plus]; have e : (k.natAbs:ℤ)=k := by omega
    exact congrArg (fun x : ℚ ↦ (run rest).point+x/3) (show (k.natAbs:ℚ)=(k:ℚ) by simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (Int.cast : ℤ → ℚ) e)

/-- In the two representations the scaled cusp is x/n or x/(3n). Fricke inversion interchanges them. -/
private def denom (large : Bool) (n : ℕ) : ℤ := if large then 3*(n:ℤ) else n
private def height (large : Bool) (n : ℕ) := if large then 7*n else 4*n

private def walk : ℕ → Bool → ℤ → ℕ → List Move
  | 0, _, _, _ => []
  | fuel+1, large, x, n =>
    let d := denom large n
    let k := (2*x+d)/(2*d)
    let b := x-k*d
    shift k (if b=0 then [] else .inv :: walk fuel (!large) (if b<0 then (n:ℤ) else -(n:ℤ)) b.natAbs)

private theorem walk_point (fuel : ℕ) (large : Bool) (x : ℤ) (n : ℕ) (hn : 0<n) (hf : height large n≤fuel) :
    (run (walk fuel large x n)).point=(x:ℚ)/(denom large n:ℚ)/3 := by
  induction fuel generalizing large x n with
  | zero => cases large <;> simp [height] at hf <;> omega
  | succ fuel ih =>
    let d := denom large n
    have hd : 0<d := by cases large <;> simp [d,denom] <;> omega
    let k := (2*x+d)/(2*d)
    let b := x-k*d
    have hlo : -d≤2*b := by
      have e := Int.ediv_mul_le (2*x+d) (b:=2*d) (by omega); dsimp [b,k]; linarith
    have hhi : 2*b<d := by
      have e := Int.lt_ediv_add_one_mul_self (2*x+d) (b:=2*d) (by omega); dsimp [b,k]; linarith
    have hdq : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
    have heq : (x:ℚ)/(d:ℚ)/3 = (b:ℚ)/d/3+(k:ℚ)/3 := by
      dsimp [b]; push_cast; field_simp; ring
    rw [walk, shift_point]; change _ = (x:ℚ)/(d:ℚ)/3
    rw [heq]; congr 1
    by_cases hb : b=0
    · change (run (if b=0 then [] else _)).point = _; rw [if_pos hb,hb]; simp [run]
    change (run (if b=0 then [] else _)).point = _; rw [if_neg hb]
    have hn' : 0<b.natAbs := by omega
    have hf' : height (!large) b.natAbs ≤ fuel := by
      cases large <;> simp [height,denom,d] at hlo hhi hf ⊢ <;> omega
    have hi := ih (!large) (if b<0 then (n:ℤ) else -(n:ℤ)) b.natAbs hn' hf'
    simp only [run,move]; rw [hi]
    have hnq : (n:ℚ)≠0 := by exact_mod_cast hn.ne'
    have hbq : (b:ℚ)≠0 := by exact_mod_cast hb
    have hd' : (denom (!large) b.natAbs:ℚ)≠0 := by cases large <;> simp [denom] <;> omega
    have hz : (((if b<0 then (n:ℤ) else -(n:ℤ)):ℤ):ℚ)/(denom (!large) b.natAbs:ℚ)/3≠0 := by
      apply div_ne_zero (div_ne_zero _ hd') (by norm_num); split_ifs <;> simp [hnq]
    rw [if_neg hz]
    by_cases hneg : b<0
    · have hh : (b.natAbs:ℚ)= -(b:ℚ) := by simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (Int.cast : ℤ → ℚ) (show (b.natAbs:ℤ)= -b by omega)
      have hbr : (b:ℚ)<0 := by exact_mod_cast hneg
      cases large <;> simp [d,denom,hneg,abs_of_neg hbr] <;> field_simp [hnq,hbq] <;> ring
    · have hh : (b.natAbs:ℚ)=(b:ℚ) := by simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) (show (b.natAbs:ℤ)= b by omega)
      have hbr : 0≤(b:ℚ) := by exact_mod_cast (le_of_not_gt hneg)
      cases large <;> simp [d,denom,hneg,abs_of_nonneg hbr] <;> field_simp [hnq,hbq] <;> ring

def evaluate (r : ℚ) := run (walk (4*r.den) false (3*r.num) r.den)

theorem point (r : ℚ) : (evaluate r).point=r := by
  rw [evaluate,walk_point _ _ _ _ r.den_pos (by rfl)]
  simp only [denom,Bool.false_eq_true,if_false,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  conv_rhs => rw [←Rat.num_div_den r]
  ring

theorem good (r : ℚ) : BSDMordellPrior.OMABL.leadB_Good base ω (r:ℝ) (evaluate r).value := by
  have h := run_good (walk (4*r.den) false (3*r.num) r.den)
  change BSDMordellPrior.OMABL.leadB_Good base ω ((evaluate r).point:ℝ) _ at h
  rwa [point] at h

end BSDFermatCuspEvaluator

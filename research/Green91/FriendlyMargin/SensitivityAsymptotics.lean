import DyadicMoments

/-! # Asymptotic edit and influence budgets for the dyadic classes -/

namespace FriendlyGraph
open Real Finset Filter
open scoped Topology

theorem pivot_tendsto : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (2^k:ℕ)] with n h
  exact Nat.le_log_of_pow_le (by decide) h

theorem number_of_scales (n : ℕ) : Nat.log 2 (n.choose 2)+1≤2*Nat.log 2 n+3 := by
  let L := Nat.log 2 n
  have top : n<2^(L+1) := Nat.lt_pow_succ_log_self (by decide) n
  have sq : n^2<(2^(L+1))^2 := Nat.pow_lt_pow_left top (by decide)
  rw [←pow_mul] at sq
  have h := Nat.log_lt_of_lt_pow' (by positivity : (L+1)*2≠0) ((Nat.choose_le_pow n 2).trans_lt sq)
  change _≤2*L+3; omega

theorem root_pivot (n : ℕ) (pos : 0<n) :
    (√(2:ℝ))^(Nat.log 2 n)≤√(n:ℝ) := by
  have h : ((2:ℝ)^Nat.log 2 n)≤n := by exact_mod_cast Nat.pow_log_le_self 2 pos.ne'
  apply (le_sqrt (by positivity) (by positivity)).mpr
  rwa [←pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]

private theorem small_linear_over_exp {a b : ℝ} (ha : 0<a) (hb : 1<b) :
    ∀ᶠ L : ℕ in atTop, 9*(2*(L:ℝ)+3)≤a*b^L := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hb
  have e := (show Tendsto (fun L : ℕ => (L:ℝ)/b^L) atTop (𝓝 0) by simpa using h).eventually_lt_const (show 0<a/45 by positivity)
  filter_upwards [e,eventually_ge_atTop (1:ℕ)] with L hL lp
  have t := (div_lt_iff₀ (pow_pos (lt_trans zero_lt_one hb) L)).mp hL
  have one : (1:ℝ)≤L := by exact_mod_cast lp
  nlinarith

theorem eventual_radius_budget {δ : ℝ} (dp : 0<δ) :
    ∀ᶠ n : ℕ in atTop,
      let L := Nat.log 2 n
      let T := (δ/272)*(√(2:ℝ))^L
      (sensitivityRadius n (fun j => dyadicRate L j.val T):ℝ)≤δ*√(n:ℝ) := by
  have sb : (1:ℝ)<√2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have overhead := pivot_tendsto.eventually (small_linear_over_exp (show 0<δ/2 by positivity) sb)
  filter_upwards [overhead,eventually_gt_atTop (0:ℕ)] with n hn np
  let L := Nat.log 2 n
  let x := (√(2:ℝ))^L
  let T := δ/272*x
  have size : (n:ℝ)≤2*2^L := by
    have lt : n<2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
    exact_mod_cast (by simpa [pow_succ,Nat.mul_comm] using lt.le : n≤2*2^L)
  have r := radius_cost n L (T := T) (by dsimp [T,x]; positivity) size
  have M : (Nat.log 2 (n.choose 2):ℝ)+1≤2*(L:ℝ)+3 := by exact_mod_cast number_of_scales n
  change 9*(2*(L:ℝ)+3)≤δ/2*x at hn
  have xle : x≤√(n:ℝ) := root_pivot n np
  change (sensitivityRadius n _ : ℝ)≤_
  push_cast at r
  change (sensitivityRadius n _ : ℝ)≤136*(δ/272*x)+9*((Nat.log 2 (n.choose 2):ℝ)+1) at r
  nlinarith [mul_le_mul_of_nonneg_left xle dp.le]

/-- The linear-moment cutoff grows slowly enough that, when the cutoff is
not exceeded, the fourth power of the squared-influence sum times the number
of coordinates is at most one. -/
theorem eventual_linear_budget {κ : ℝ} (kp : 0<κ) :
    ∀ᶠ n : ℕ in atTop, let L := Nat.log 2 n
      let M := Nat.log 2 (n.choose 2)+1
      let T := κ*(√(2:ℝ))^L
      (2*((M:ℝ)*(2*2^L/T)*weightBase^(L+2)))^8 ≤ (n.choose 2:ℝ)^3 := by
  let q := weightBase
  let C := 20*q^2/κ
  have qp : 0<q := by norm_num [q,weightBase]
  have cpos : 0<C := by dsimp [C,q,weightBase]; positivity
  have small := tendsto_pow_const_mul_const_pow_of_lt_one 8 (r := q^8/4)
    (by norm_num [q,weightBase]) (by norm_num [q,weightBase])
  have enough := small.eventually_lt_const (show (0:ℝ)<1/(64*C^8) by positivity)
  filter_upwards [pivot_tendsto.eventually enough,pivot_tendsto.eventually (eventually_ge_atTop (1:ℕ)),
    eventually_ge_atTop (2:ℕ)] with n h Lpos np
  let L := Nat.log 2 n
  let x := (√(2:ℝ))^L
  let N := (2:ℝ)^L
  have xp : 0<x := by dsimp [x]; positivity
  have x2 : x^2=N := by dsimp [x,N]; rw [←pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]
  have M : (Nat.log 2 (n.choose 2)+1:ℕ)≤5*L := by have := number_of_scales n; dsimp [L] at *; omega
  have M' : ((Nat.log 2 (n.choose 2)+1:ℕ):ℝ)≤5*(L:ℝ) := by exact_mod_cast M
  have low : N≤(n:ℝ) := by dsimp [N,L]; exact_mod_cast Nat.pow_log_le_self 2 (by omega : n≠0)
  have pair : 2*(n.choose 2:ℝ)=(n:ℝ)*((n:ℝ)-1) := by
    have g : 2*n.choose 2=n*(n-1) := by simpa [Nat.mul_comm] using Nat.choose_succ_right_eq n 1
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : 1≤n),Nat.cast_one] using congrArg (Nat.cast : ℕ → ℝ) g
  have nn : (2:ℝ)≤n := by exact_mod_cast np
  have npow : N^2/4≤(n.choose 2:ℝ) := by
    have sq := pow_le_pow_left₀ (show 0≤N by dsimp [N]; positivity) low 2
    nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) (sub_nonneg.mpr nn)]
  have linear : 2*((((Nat.log 2 (n.choose 2)+1:ℕ):ℝ))*(2*N/(κ*x))*q^(L+2))≤ C*(L:ℝ)*x*q^L := by
    rw [←x2,show 2*x^2/(κ*x)=2*x/κ by field_simp]
    calc _ ≤ 2*(5*(L:ℝ)*(2*x/κ)*q^(L+2)) := by gcongr
         _ = _ := by simp only [C,pow_add]; ring
  have lowPower : (C*(L:ℝ)*x*q^L)^8 ≤ (N^2/4)^3 := by
    change (L:ℝ)^8*(q^8/4)^L<1/(64*C^8) at h
    have ratio := (lt_div_iff₀ (show 0<64*C^8 by positivity)).mp h
    have hp : 0<N^2 := by dsimp [N]; positivity
    have scales : (4:ℝ)^L=N^2 := by dsimp [N]; rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
    rw [div_pow,scales,←pow_mul,Nat.mul_comm 8 L,pow_mul] at ratio
    have mult := (div_lt_iff₀ hp).mp (show ((L:ℝ)^8*(q^L)^8*(64*C^8))/N^2 < 1 by
      calc _ = (L:ℝ)^8*((q^L)^8/N^2)*(64*C^8) := by ring
           _ < 1 := ratio)
    have x8 : x^8=N^4 := by rw [show 8=2*4 by decide,pow_mul,x2]
    rw [mul_pow,mul_pow,mul_pow,x8]
    nlinarith [mul_le_mul_of_nonneg_right mult.le (show 0≤N^4 by positivity)]
  change (2*(_*(2*N/(κ*x))*q^(L+2)))^8≤_
  exact (pow_le_pow_left₀ (by dsimp [q,weightBase,N]; positivity) linear 8).trans
    (lowPower.trans (pow_le_pow_left₀ (by positivity) npow 3))

#print axioms eventual_radius_budget
#print axioms eventual_linear_budget
end FriendlyGraph

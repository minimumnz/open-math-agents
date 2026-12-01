import DyadicRates

/-! # Costs of the dyadic sensitivity test -/

namespace FriendlyGraph
open Real Finset

theorem sqrt_scale_weight (L j : ℕ) {T : ℝ} (ht : 0<T) :
    √((2:ℝ)^(j+1))*dyadicRate L j T =
      √2*(√2)^L/T*(weightBase/√2)^scaleDistance L j := by
  have nz : √(2:ℝ)≠0 := by positivity
  have root (k : ℕ) : √((2:ℝ)^k)=(√2)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  rw [root]; dsimp only [dyadicRate,scaleDistance]
  by_cases lo : j≤L
  · rw [if_pos lo,if_pos lo,div_pow,pow_succ]
    have eq : (√2)^L=(√(2:ℝ))^j*(√2)^(L-j) := by rw [←pow_add]; congr 1; omega
    rw [eq]; field_simp
  · rw [if_neg lo,if_neg lo,pow_succ]
    have eq : (√(2:ℝ))^j=(√2)^L*(√2)^(j-L) := by rw [←pow_add]; congr 1; omega
    have split : weightBase/2=(weightBase/√2)/√2 := by field_simp; rw [Real.sq_sqrt (by norm_num)]
    rw [eq,split,div_pow]; field_simp

theorem sqrt_moment_cost (M L : ℕ) {T : ℝ} (ht : 0<T) :
    (∑ j : Fin M, √((2:ℝ)^(j.val+1))*dyadicRate L j.val T) ≤
      10*(√2)^(L+1)/T := by
  simp_rw [sqrt_scale_weight _ _ ht]
  rw [←mul_sum]
  have q0 : 0≤weightBase/√2 := by unfold weightBase; positivity
  have q1 : weightBase/√2 ≤ 4/5 := by
    rw [div_le_iff₀ (by positivity)]
    have l : (4/3:ℝ)≤√2 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num [weightBase]; linarith
  have bound := scale_sum M L q0 (q1.trans_lt (by norm_num))
  have budget : (2:ℝ)/(1-weightBase/√2)≤10 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  apply (mul_le_mul_of_nonneg_left (bound.trans budget) (by positivity)).trans_eq
  rw [pow_succ]; ring

theorem radius_cost (n L : ℕ) {T : ℝ} (ht : 0<T) (size : (n:ℝ)≤2*(2:ℝ)^L) :
    (sensitivityRadius n (fun j => dyadicRate L j.val T):ℝ) ≤
      136*T+9*(Nat.log 2 (n.choose 2)+1:ℕ) := by
  let M := Nat.log 2 (n.choose 2)+1
  have weights := scale_sum M L (q := 1/weightBase) (by norm_num [weightBase]) (by norm_num [weightBase])
  have w : (∑ j : Fin M, (1/weightBase)^scaleDistance L j.val)≤34 := by
    convert weights using 1; norm_num [weightBase]
  unfold sensitivityRadius
  push_cast
  calc _ ≤ ∑ j : Fin M, (4*T*(1/weightBase)^scaleDistance L j.val+9) :=
             sum_le_sum fun j _ => dyadic_radius ht size
       _ = 4*T*(∑ j : Fin M, (1/weightBase)^scaleDistance L j.val)+9*M := by
             rw [sum_add_distrib,←mul_sum]; simp [mul_comm]
       _ ≤ _ := by
             have h := mul_le_mul_of_nonneg_left w (show 0≤4*T by positivity)
             dsimp [M] at *; push_cast at *; linarith

theorem linear_scale_cost {M L : ℕ} (width : M≤2*L+3) {T : ℝ} (ht : 0<T) :
    (∑ j : Fin M, (2:ℝ)^(j.val+1)*dyadicRate L j.val T) ≤
      (M:ℝ)*(2*(2:ℝ)^L/T)*weightBase^(L+2) := by
  have qp : 1≤weightBase := by norm_num [weightBase]
  have q0 := (show (0:ℝ)≤1 by norm_num).trans qp
  have term (j : Fin M) :
      (2:ℝ)^(j.val+1)*dyadicRate L j.val T ≤ 2*2^L/T*weightBase^(L+2) := by
    have jM := j.isLt
    rw [dyadicRate,pow_succ]
    by_cases le : j.val≤L
    · rw [if_pos le]
      have p : (2:ℝ)^j.val≤2^L := pow_le_pow_right₀ (by norm_num) le
      have q := pow_le_pow_right₀ qp (show L-j.val≤L+2 by omega)
      calc _ = 2*2^j.val/T*weightBase^(L-j.val) := by ring
           _ ≤ _ := by gcongr
    · rw [if_neg le,div_pow]
      have eq : (2:ℝ)^j.val = 2^L*2^(j.val-L) := by rw [←pow_add]; congr 1; omega
      have q := pow_le_pow_right₀ qp (show j.val-L≤L+2 by omega)
      calc _ = 2*2^L/T*weightBase^(j.val-L) := by rw [eq]; field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left q (by positivity)
  calc _ ≤ ∑ _j : Fin M, 2*2^L/T*weightBase^(L+2) := sum_le_sum fun j _ => term j
       _ = _ := by simp; ring

#print axioms sqrt_moment_cost
#print axioms radius_cost
#print axioms linear_scale_cost
end FriendlyGraph

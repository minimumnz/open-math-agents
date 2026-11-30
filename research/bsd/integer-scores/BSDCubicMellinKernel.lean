import BSDWeightedMellinBounds

/-! A normalized cubic logarithmic weight and an explicit lower bound on its
first Fourier term at the scale of the congruent-number curve with n = 1254. -/
namespace BSDCubicMellinKernel
open BSDWeightedMellinBounds Real
noncomputable section

private def P (x : ℝ) := 5040+2520*x-2520*x^2+210*x^3+42*x^4+7*x^5+x^6

private theorem P_nonnegative {x : ℝ} (hx : 0≤x) : 0≤P x := by
  rcases le_or_gt x 3 with h|h
  · have h3 : 0≤3-x := by linarith
    have he : 729*P x=5040*(3-x)^6+37800*x*(3-x)^5+90720*x^2*(3-x)^4+
        91350*x^3*(3-x)^3+35532*x^4*(3-x)^2+2835*x^5*(3-x)+1422*x^6 := by unfold P; ring
    have ht : 0≤729*P x := by rw [he]; positivity
    linarith
  · have h3 : 0≤x-3 := by linarith
    have he : P x=1422+1899*(x-3)+4743*(x-3)^2+1884*(x-3)^3+
        282*(x-3)^4+25*(x-3)^5+(x-3)^6 := by unfold P; ring
    rw [he]; positivity

theorem log_cube {t : ℝ} (ht : 1≤t) : (2/3:ℝ)*(Real.log t)^3≤t-1 := by
  let x := Real.log t
  have hx : 0≤x := Real.log_nonneg ht
  have h := Real.sum_le_exp_of_nonneg hx 8
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at h
  norm_num at h
  rw [show Real.exp x=t from Real.exp_log (by linarith)] at h
  have hp := mul_nonneg hx (P_nonnegative hx)
  unfold P at hp
  change 2/3*x^3≤t-1
  nlinarith only [hp,h]

def cubic : Weight where
  val t := (2/3:ℝ)*|Real.log t|^3
  measurable := by fun_prop
  nonneg _ := by positivity
  bound t ht := by rw [abs_of_nonneg (Real.log_nonneg ht)]; exact log_cube ht

private def increments : Finset (ℕ × ℝ) :=
  {(21,18),(55,74/3),(149,122/3),(405,182/3),(1102,254/3)}

private theorem threshold (j n : ℕ) (hn : 0<n) (he : (2.72:ℝ)^j≤n)
    {t : ℝ} (ht : (n:ℝ)<t) : (j:ℝ)^3≤(Real.log t)^3 := by
  apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 3
  apply le_trans _ (Real.log_le_log (by exact_mod_cast hn) ht.le)
  rw [Real.le_log_iff_exp_le (by exact_mod_cast hn)]
  rw [show (j:ℝ)=(j:ℝ)*1 by ring, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1≤2.72) j).trans he

private theorem step_bound (t : ℝ) (ht : 1<t) :
    (∑ e∈increments, if (e.1:ℝ)<t then e.2 else 0)≤cubic.val t := by
  classical
  norm_num [increments,cubic,Finset.sum_insert,abs_of_nonneg (Real.log_nonneg ht.le)]
  have h3 := threshold 3 21 (by decide) (by norm_num) (t:=t)
  have h4 := threshold 4 55 (by decide) (by norm_num) (t:=t)
  have h5 := threshold 5 149 (by decide) (by norm_num) (t:=t)
  have h6 := threshold 6 405 (by decide) (by norm_num) (t:=t)
  have h7 := threshold 7 1102 (by decide) (by norm_num) (t:=t)
  norm_num at h3 h4 h5 h6 h7
  have h0 := pow_nonneg (Real.log_nonneg ht.le) 3
  split_ifs <;> simp_all only [forall_const] <;> linarith

def head (q : ℝ) := 18*q^21+(74/3)*q^55+(122/3)*q^149+(182/3)*q^405+(254/3)*q^1102

theorem head_le {a : ℝ} (ha : 0<a) : head (Real.exp (-a))/a ≤ J cubic a := by
  have h := steps cubic ha increments (by intro e he; simp only [increments,Finset.mem_insert,Finset.mem_singleton] at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> decide) step_bound
  convert h using 1
  congr 1
  unfold head
  norm_num [increments,Finset.sum_insert]
  ring

theorem scale_bounds :
    (1/800:ℝ)≤OMARN.leadN_kappa 1254 ∧ OMARN.leadN_kappa 1254≤1/798 := by
  constructor <;> norm_num [OMARN.leadN_kappa] <;> linarith [Real.pi_gt_d2,Real.pi_lt_d4]

theorem exponential_bounds {a : ℝ} (hl : 1/800≤a) (hu : a≤1/798) :
    (797/798:ℝ)≤Real.exp (-a) ∧ Real.exp (-a)≤800/801 := by
  constructor
  · linarith [Real.add_one_le_exp (-a)]
  · rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num; linarith [Real.add_one_le_exp a]

theorem first_term {a : ℝ} (hl : 1/800≤a) (hu : a≤1/798) : 4/25 < a*head (Real.exp (-a)) := by
  have hq := (exponential_bounds hl hu).1
  have hm : head (797/798) ≤ head (Real.exp (-a)) := by unfold head; gcongr
  have hn : (128:ℝ) < head (797/798) := by
    have h : (128:ℚ)<18*(797/798:ℚ)^21+(74/3)*(797/798)^55+(122/3)*(797/798)^149+
        (182/3)*(797/798)^405+(254/3)*(797/798)^1102 := by decide +kernel
    unfold head
    have hc := (Rat.cast_lt (K:=ℝ)).mpr h
    push_cast at hc
    exact hc
  have hpos : 0<a := by linarith
  nlinarith [mul_pos hpos (sub_pos.mpr (hn.trans_le hm))]

end
end BSDCubicMellinKernel

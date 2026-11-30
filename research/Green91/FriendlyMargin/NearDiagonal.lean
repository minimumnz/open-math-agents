import OverlapReflection

/-! # Exponential control of all sufficiently small overlap classes -/

namespace FriendlyGraph
open Finset Real

/-- For every exponential slack, a positive linear width of near-diagonal
overlaps has total squared-binomial multiplicity within that slack. -/
theorem small_overlap_count {η : ℝ} (pos : 0<η) :
    ∃ δ : ℝ, 0<δ ∧ ∀ k : ℕ,
      ∑ j∈(range (k+1)).filter (fun j : ℕ => (j:ℝ)≤δ*k), (k.choose j:ℝ)^2 ≤ (1+η)^k := by
  classical
  let x := min (1/2:ℝ) (log (1+η)/4)
  have lp : 0<log (1+η) := log_pos (by linarith)
  have hx : 0<x := lt_min (by norm_num) (by positivity)
  have small : x<1 := (min_le_left _ _).trans_lt (by norm_num)
  have budget : 4*x≤log (1+η) := by linarith [show x≤log (1+η)/4 from min_le_right _ _]
  have neg : 0 < -log x := neg_pos.mpr (log_neg hx small)
  refine ⟨x/(-log x),div_pos hx neg,?_⟩
  intro k
  let S := (range (k+1)).filter (fun j : ℕ => (j:ℝ)≤x/(-log x)*k)
  have tilt (j : ℕ) (hj : j∈S) : 1 ≤ exp ((k:ℝ)*x) * x^j := by
    have cut := (mem_filter.mp hj).2
    have cut' : (j:ℝ) ≤ (x*k)/(-log x) := by convert cut using 1 <;> ring
    have bound := (le_div_iff₀ neg).mp cut'
    have pw : x^j=exp ((j:ℝ)*log x) := by rw [exp_nat_mul,exp_log hx]
    rw [pw,←exp_add,one_le_exp_iff]
    linarith
  have weights : (∑ j∈S, x^j*(k.choose j:ℝ)) ≤ (x+1)^k := by
    rw [add_pow]; simp only [one_pow,mul_one]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have mass : (∑ j∈S, (k.choose j:ℝ)) ≤ exp ((k:ℝ)*x)*(x+1)^k := by
    calc _ ≤ ∑ j∈S, (exp ((k:ℝ)*x)*x^j)*(k.choose j:ℝ) := sum_le_sum fun j hj => by
               simpa using mul_le_mul_of_nonneg_right (tilt j hj) (Nat.cast_nonneg (k.choose j) : 0≤(k.choose j:ℝ))
         _ = exp ((k:ℝ)*x)*(∑ j∈S, x^j*(k.choose j:ℝ)) := by rw [mul_sum]; simp only [mul_assoc]
         _ ≤ _ := mul_le_mul_of_nonneg_left weights (exp_pos _).le
  have mass' : (∑ j∈S, (k.choose j:ℝ)) ≤ exp ((k:ℝ)*x) * exp ((k:ℝ)*x) := by
    apply mass.trans
    rw [exp_nat_mul]
    gcongr
    exact add_one_le_exp x
  change (∑ j∈S, (k.choose j:ℝ)^2) ≤ _
  calc _ ≤ (∑ j∈S, (k.choose j:ℝ))^2 := sum_sq_le_sq_sum_of_nonneg fun _ _ => by positivity
       _ ≤ (exp ((k:ℝ)*x)*exp ((k:ℝ)*x))^2 := by gcongr
       _ = exp ((k:ℝ)*(4*x)) := by rw [sq,←exp_add,←exp_add]; congr 1; ring
       _ ≤ exp ((k:ℝ)*log (1+η)) := by gcongr
       _ = _ := by rw [exp_nat_mul,exp_log (by linarith)]

#print axioms small_overlap_count
end FriendlyGraph

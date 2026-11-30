import FriendlyMomentLimit
import Assumption

/-! # Exponential rates in the two bisection moments -/

namespace FriendlyGraph
open Real Filter Set FriendlyGaussian
open scoped Topology

/-- The full second-moment exponent on the subcritical side of the critical root. -/
theorem global_score_bound {γ v : ℝ} (h : VariationalConclusion γ v) (pos : 0≤firstPeak γ)
    {b : ℝ} (hb : b∈Icc 0 1) (x y : ℝ) : score γ b x y ≤ 4*firstPeak γ := by
  have endpoint {u : ℝ} (hu : u∈Icc 0 0.001) (x y : ℝ) : score γ u x y ≤ 4*firstPeak γ :=
    (h.endpoint.2 ⟨u,hu,x,y,rfl⟩).trans (by linarith)
  by_cases lo : b≤0.001
  · exact endpoint ⟨hb.1,lo⟩ x y
  by_cases hi : 0.999≤b
  · rw [←score_symmetry]; exact endpoint ⟨by linarith [hb.2],by linarith⟩ y x
  exact h.interior.2 ⟨b,⟨by linarith,by linarith⟩,x,y,rfl⟩

noncomputable def centralWeight (k : ℕ) : ℝ := (k.centralBinom:ℝ)/4^k
noncomputable def momentScale (k : ℕ) (f : ℝ) : ℝ := centralWeight k * exp (2*k*f)

/-- For every fixed positive lower bound on the first-moment exponent, the
exponential term beats the polynomial loss from choosing a bisection. -/
theorem diagonal_absorption {p : ℝ} (hp : 0<p) :
    ∀ᶠ k : ℕ in atTop, ∀ f : ℝ, p≤f → (exp p)^k ≤ momentScale k f := by
  have decay := tendsto_self_mul_const_pow_of_lt_one (exp_pos (-p)).le
    (show exp (-p)<1 by simpa using neg_lt_zero.mpr hp)
  filter_upwards [decay.eventually_lt_const (by norm_num : (0:ℝ)<1), eventually_ge_atTop (4:ℕ)] with k small hk
  intro f hf
  have scale : 1 ≤ (k:ℝ)*centralWeight k := by
    unfold centralWeight; rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [one_mul]; exact_mod_cast (Nat.four_pow_lt_mul_centralBinom k hk).le
  have power : (k:ℝ) ≤ (exp p)^k := by
    change (k:ℝ)*(exp (-p))^k < 1 at small
    rw [exp_neg,inv_pow,←div_eq_mul_inv] at small
    exact le_of_lt (by simpa using (div_lt_iff₀ (by positivity)).mp small)
  have w : 0 ≤ centralWeight k := by unfold centralWeight; positivity
  have lower : 1 ≤ (exp p)^k*centralWeight k :=
    scale.trans (mul_le_mul_of_nonneg_right power w)
  have posPow : 0≤(exp p)^k := by positivity
  calc (exp p)^k = (exp p)^k*1 := by ring
       _ ≤ (exp p)^k*((exp p)^k*centralWeight k) := mul_le_mul_of_nonneg_left lower posPow
       _ = centralWeight k*exp (2*k*p) := by
         rw [←Real.exp_nat_mul,←mul_assoc,←Real.exp_add,mul_comm _ (centralWeight k)]
         congr 2 <;> ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hf (by positivity))) w

/-- Cancellation after the two exponent estimates have been applied. -/
theorem relative_moment_bound {a b M Q W D : ℝ}
    (a0 : 0<a) (b0 : 0≤b) (positive : 0<M) (w0 : 0≤W)
    (first : a*W≤M) (diagonal : D≤W) (second : Q≤b*(D*M+W^2)) :
    Q ≤ (b*(1/a+1/a^2))*M^2 := by
  have bound : W≤M/a := (le_div_iff₀ a0).mpr (by linarith)
  have d := mul_le_mul_of_nonneg_right (diagonal.trans bound) positive.le
  have sq := pow_le_pow_left₀ w0 bound 2
  apply second.trans
  calc _ ≤ b*((M/a)*M+(M/a)^2) := mul_le_mul_of_nonneg_left (add_le_add d sq) b0
       _ = _ := by field_simp

#print axioms diagonal_absorption
#print axioms relative_moment_bound
end FriendlyGraph

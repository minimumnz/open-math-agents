import BSDLogSplineCertificate

/-! A certified finite prefix of the Fourier series gives a lower bound for
the second logarithmic moment at every positive scale. -/
namespace BSDLogSplineMoment
open BSDLogSplineCertificate BSDSecondIntegral MeasureTheory Set

private noncomputable def shape (k b t : ℝ) := Real.exp (-k*t)*(max 0 (Real.log t-Real.log b))^2

private theorem integrable_shape {k b : ℝ} (hk : 0<k) (hb : 1≤ b) :
    IntegrableOn (shape k b) (Ioi 1) := by
  apply (BSDSecondIntegral.integrable hk).mono' (by unfold shape; fun_prop)
  rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
  change ‖Real.exp (-k*t)*(max 0 (Real.log t-Real.log b))^2‖≤_
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (Real.log_nonneg (le_of_lt ht)) (sub_le_self _ (Real.log_nonneg hb))) _

private theorem shape_integral (k : ℝ) {b : ℝ} (hb : 1≤ b) :
    (∫ t in Ioi (1:ℝ), shape k b t) = b*J (k*b) := by
  have bp : 0<b := by linarith
  let g := fun t : ℝ ↦ Real.exp (-k*t)*Real.log (t/b)^2
  have sub : Ioi b ⊆ Ioi (1:ℝ) := Ioi_subset_Ioi hb
  have ident : (∫ t in Ioi (1:ℝ), shape k b t) = ∫ t in Ioi (1:ℝ), (Ioi b).indicator g t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0<t := lt_trans zero_lt_one ht
    by_cases H : b<t
    · rw [indicator_of_mem (show t∈Ioi b from H)]
      dsimp [shape,g]; rw [Real.log_div ht'.ne' bp.ne',max_eq_right (sub_nonneg.mpr (Real.log_le_log bp H.le))]
    · rw [indicator_of_notMem (show t∉Ioi b from H)]
      simp [shape,max_eq_left (sub_nonpos.mpr (Real.log_le_log ht' (le_of_not_gt H)))]
  rw [ident,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr sub]
  have eq := integral_comp_mul_left_Ioi' g 1 bp
  have val (t : ℝ) : g (b*t)=Real.exp (-(k*b)*t)*Real.log t^2 := by
    dsimp [g]; rw [mul_div_cancel_left₀ _ bp.ne']; ring_nf
  simp only [val,smul_eq_mul,mul_one] at eq
  exact eq.symm

theorem profile_integrable (a : ℕ → ℤ) (N : ℕ) {k : ℝ} (hk : 0<k) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-k*t)*profile a N (Real.log t)) (Ioi 1) := by
  have eq (t : ℝ) : Real.exp (-k*t)*profile a N (Real.log t) =
      ∑ j ∈ Finset.range N, weight a j*shape k (j+1) t := by
    rw [profile,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; dsimp [shape,node]; ring
  simp only [eq]
  exact integrable_finsetSum _ fun j _ ↦ (integrable_shape hk (by linarith [Nat.cast_nonneg (α:=ℝ) j])).const_mul _

theorem profile_integral (a : ℕ → ℤ) (N : ℕ) {k : ℝ} (hk : 0<k) :
    (∫ t in Ioi (1:ℝ), Real.exp (-k*t)*profile a N (Real.log t)) =
      ∑ j ∈ Finset.range N, (a j:ℝ)*J (k*(j+1:ℝ)) := by
  let f (j : ℕ) (t : ℝ) := weight a j*shape k (j+1) t
  have hint (j : ℕ) : IntegrableOn (f j) (Ioi 1) :=
    (integrable_shape hk (by linarith [Nat.cast_nonneg (α:=ℝ) j] : (1:ℝ)≤ (j:ℝ)+1)).const_mul _
  have hv (t : ℝ) : ∑ j ∈ Finset.range N, f j t = Real.exp (-k*t)*profile a N (Real.log t) := by
    rw [profile,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; dsimp [f,shape,node]; ring
  simp_rw [← hv,integral_finsetSum _ (fun j _ ↦ hint j)]
  apply Finset.sum_congr rfl; intro j _
  dsimp only [f]
  rw [integral_const_mul,shape_integral k (by linarith [Nat.cast_nonneg (α:=ℝ) j]),weight]
  field_simp

theorem finite_nonneg {P : ℕ} (hp : 0<P) (a : ℕ → ℤ) (N : ℕ) (h : (run P a N).valid)
    (hs : 0≤(run P a N).slope) {k : ℝ} (hk : 0<k) :
    0 ≤ ∑ j ∈ Finset.range N, (a j:ℝ)*J (k*(j+1:ℝ)) := by
  rw [←profile_integral a N hk]
  exact integral_nonneg fun t ↦ mul_nonneg (Real.exp_pos _).le (nonnegative hp a N h hs _)

def adjusted (a : ℕ → ℤ) (j : ℕ) := 8*a (j+1) - if j=0 then 1 else 0

/-- Retain one eighth of the initial kernel as a positive margin for the omitted tail. -/
theorem prefix_bound {P N : ℕ} (hp : 0<P) (hn : 0<N) (a : ℕ → ℤ)
    (h : (run P (adjusted a) N).valid) (hs : 0≤(run P (adjusted a) N).slope) {k : ℝ} (hk : 0<k) :
    J k ≤ 8 * ∑ j ∈ Finset.range N, (a (j+1):ℝ)*J (k*(j+1:ℝ)) := by
  have H := finite_nonneg hp (adjusted a) N h hs hk
  have ident (j : ℕ) : (adjusted a j:ℝ)*J (k*(j+1:ℝ)) =
      8*((a (j+1):ℝ)*J (k*(j+1:ℝ))) - (if j=0 then J k else 0) := by
    by_cases e : j=0 <;> simp [adjusted,e] <;> ring
  simp only [ident,Finset.sum_sub_distrib,←Finset.mul_sum] at H
  simpa [Finset.mem_range.mpr hn] using (sub_nonneg.mp H)

end BSDLogSplineMoment

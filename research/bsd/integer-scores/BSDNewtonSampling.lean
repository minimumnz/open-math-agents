import Mathlib

/-! Newton extrapolation at an integer grid index beyond the sampling nodes. -/

namespace BSDNewtonSampling

open Finset Filter
open scoped fwdDiff Topology

/-- Truncate the Gregory–Newton sum at order m. -/
noncomputable def extrapolate (m K : ℕ) (f : ℂ → ℂ) : ℂ :=
  ∑ k ∈ range (m+1), (K.choose k) • ((fwdDiff (1:ℂ))^[k] f) 0

/-- Values of a polynomial of degree at most m are recovered exactly even outside the grid. -/
theorem extrapolate_polynomial (m K : ℕ) (hm : m ≤ K) (P : Polynomial ℂ)
    (hp : P.natDegree ≤ m) : extrapolate m K P.eval = P.eval (K:ℂ) := by
  have h := shift_eq_sum_fwdDiff_iter (1:ℂ) P.eval K 0
  simp only [nsmul_eq_mul, mul_one, zero_add] at h
  rw [h, extrapolate]
  simp only [nsmul_eq_mul]
  apply sum_subset (range_mono (by omega))
  intro k _ hk
  have hd : P.natDegree < k := by simp at hk; omega
  simp [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd]

private theorem diff_bound (f g : ℂ → ℂ) (x : ℂ) (k : ℕ) (e : ℝ)
    (h : ∀ j : ℕ, j ≤ k → ‖f (x+j)-g (x+j)‖ ≤ e) :
    ‖((fwdDiff (1:ℂ))^[k] f) x-((fwdDiff (1:ℂ))^[k] g) x‖ ≤ 2^k*e := by
  induction k generalizing x with
  | zero => simpa using h 0 (by omega)
  | succ k ih =>
    have hl := ih x (fun j hj ↦ h j (by omega))
    have hh := ih (x+1) (fun j hj ↦ by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm 1 (j:ℂ)] using h (j+1) (by omega))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [fwdDiff]
    rw [show ∀ a b c d : ℂ, (a-b)-(c-d)=(a-c)-(b-d) by intros; ring]
    apply (norm_sub_le _ _).trans
    rw [pow_succ]
    linarith

/-- A uniform approximation on the grid costs at most 2^(2K) in extrapolation.
The bound is independent of the size or phase of the function values. -/
theorem extrapolate_stability (m K : ℕ) (hm : m ≤ K) (f g : ℂ → ℂ) (e : ℝ)
    (he : 0 ≤ e) (h : ∀ j : ℕ, j ≤ m → ‖f j-g j‖ ≤ e) :
    ‖extrapolate m K f-extrapolate m K g‖ ≤ (4:ℝ)^K*e := by
  unfold extrapolate
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ k ∈ range (m+1), (K.choose k:ℝ) * ((2:ℝ)^K * e) := by
      apply sum_le_sum
      intro k hk
      have hk' : k ≤ m := by simpa using hk
      rw [← smul_sub, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
      gcongr
      apply (diff_bound f g 0 k e (fun j hj ↦ by simpa using h j (hj.trans hk'))).trans
      gcongr
      · norm_num
      · exact hk'.trans hm
    _ ≤ ∑ k ∈ range (K+1), (K.choose k:ℝ) * ((2:ℝ)^K * e) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
    _ = _ := by
      rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_assoc, ← mul_pow]
      norm_num

/-- The same extrapolator turns a geometric input into a positive binomial
polynomial for a real ratio greater than or equal to one. -/
theorem extrapolate_geometric (m K : ℕ) (φ : AddChar ℂ ℂ) :
    extrapolate m K φ = ∑ k ∈ range (m+1), (K.choose k:ℂ) * (φ 1-1)^k := by
  simp [extrapolate, fwdDiff_addChar_eq, nsmul_eq_mul]

/-- A single bound on the large circle controls degree-m polynomial approximation
on the whole disk of radius four. -/
theorem entire_polynomial_approximation (L : ℂ → ℂ) (hL : Differentiable ℂ L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧
      ∀ z : ℂ, ‖z‖ ≤ 4 → ‖L z-P.eval z‖ ≤ (1/512:ℝ)^m*M := by
  let a (j : ℕ) := (j.factorial:ℂ)⁻¹ * iteratedDeriv j L 0
  have hs (z : ℂ) : HasSum (fun j : ℕ ↦ a j*z^j) (L z) := by
    apply (Complex.hasSum_taylorSeries_of_entire hL 0 z).congr_fun
    intro j
    simp [a, smul_eq_mul, mul_comm, mul_left_comm]
  let b (j : ℕ) := ‖a j*(2048:ℂ)^j‖
  have hb : Summable b := (hs 2048).summable.norm
  refine ⟨∑' j, b j, tsum_nonneg (fun _ ↦ norm_nonneg _), ?_⟩
  intro m
  let P : Polynomial ℂ := ∑ j ∈ range (m+1), Polynomial.monomial j (a j)
  refine ⟨P,Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj ↦
    (Polynomial.natDegree_monomial_le (a j)).trans (by simpa using hj)),?_⟩
  intro z hz
  have hp : P.eval z = ∑ j ∈ range (m+1), a j*z^j := by
    simp [P, Polynomial.eval_finsetSum]
  rw [hp, ← ((hasSum_nat_add_iff' (m+1)).mpr (hs z)).tsum_eq]
  have ht (j : ℕ) (hj : m ≤ j) : ‖a j*z^j‖ ≤ (1/512:ℝ)^m*b j := by
    simp only [b, norm_mul, norm_pow]
    have hz' : ‖z‖ ≤ (1/512:ℝ)*‖(2048:ℂ)‖ := by norm_num; exact hz
    calc
      _ ≤ ‖a j‖ * ((1/512:ℝ)*‖(2048:ℂ)‖)^j := by gcongr
      _ = (1/512:ℝ)^j * (‖a j‖ * ‖(2048:ℂ)‖^j) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/512:ℝ)) (by norm_num) hj) (by positivity)
  have hd := (hasSum_nat_add_iff' (m+1)).mpr (hs z)
  have htail : Summable (fun j : ℕ ↦ b (j+(m+1))) := (summable_nat_add_iff _).mpr hb
  apply (norm_tsum_le_tsum_norm hd.summable.norm).trans
  apply (hd.summable.norm.tsum_le_tsum (fun j ↦ ht _ (by omega))
    (htail.mul_left ((1/512:ℝ)^m))).trans
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hadd := hb.sum_add_tsum_nat_add (m+1)
  exact le_of_add_le_add_left (a := ∑ j ∈ range (m+1), b j) (by
    linarith [sum_nonneg (s := range (m+1)) (fun j _ ↦ (norm_nonneg (a j*(2048:ℂ)^j)))])

/-- Extrapolation from the nodes 4-j/m to any index K between m and 3m costs
exponentially little for an entire function. No zero-free region is required. -/
theorem entire_extrapolation (L : ℂ → ℂ) (hL : Differentiable ℂ L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m K : ℕ, 0 < m → m ≤ K → K ≤ 3*m →
      ‖extrapolate m K (fun z ↦ L (4-z/m)) - L (4-(K:ℂ)/m)‖ ≤ M*(1/8:ℝ)^m := by
  obtain ⟨M,hM,ha⟩ := entire_polynomial_approximation L hL
  refine ⟨2*M,by positivity,?_⟩
  intro m K hm hmK hK
  let node := fun z : ℂ ↦ 4-z/m
  have hd (j : ℕ) (hj : j ≤ 3*m) : ‖node j‖ ≤ 4 := by
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hz : (j:ℝ)/m ≤ 3 := (div_le_iff₀ hm').mpr (by exact_mod_cast hj)
    have hreal : node j = ((4-(j:ℝ)/m:ℝ):ℂ) := by push_cast; rfl
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) j) hm'.le]
  obtain ⟨P,hP,herr⟩ := ha m
  let Q := P.comp (Polynomial.C (4:ℂ) - Polynomial.C ((m:ℂ)⁻¹)*Polynomial.X)
  have hQ (z : ℂ) : Q.eval z = P.eval (node z) := by
    simp only [Q,node,Polynomial.eval_comp,Polynomial.eval_sub,Polynomial.eval_C,
      Polynomial.eval_mul,Polynomial.eval_X,div_eq_mul_inv]
    rw [mul_comm]
  have hdeg : Q.natDegree ≤ m := by
    apply Polynomial.natDegree_comp_le.trans
    apply le_trans _ hP
    have hlin : (Polynomial.C (4:ℂ) - Polynomial.C ((m:ℂ)⁻¹)*Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    simpa using (Nat.mul_le_mul_left P.natDegree hlin)
  let e := (1/512:ℝ)^m*M
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hs := extrapolate_stability m K hmK (L ∘ node) Q.eval e he (by
    intro j hj
    rw [Function.comp_apply, hQ]
    exact herr _ (hd _ (by omega)))
  rw [extrapolate_polynomial m K hmK Q hdeg, hQ] at hs
  have hlast := herr _ (hd _ hK)
  calc
    _ ≤ ‖extrapolate m K (L ∘ node)-P.eval (node K)‖ + ‖P.eval (node K)-L (node K)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (4:ℝ)^K*e + e := add_le_add hs (by rwa [norm_sub_rev])
    _ ≤ (4:ℝ)^(3*m)*e + (4:ℝ)^(3*m)*e := by
      apply add_le_add
      · gcongr; norm_num
      · exact le_mul_of_one_le_left he (one_le_pow₀ (by norm_num))
    _ = _ := by
      dsimp [e]
      rw [pow_mul, show (4:ℝ)^3 = 64 by norm_num]
      rw [← mul_assoc, ← mul_pow]
      norm_num
      ring

end BSDNewtonSampling

import BSDRankSampling
import BSDNewtonSampling

/-! Rounding errors for the integer weights in the central-order criterion. -/

namespace BSDRankSampling

open Finset

noncomputable def binomialSum (m K : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (m+1), (K.choose k:ℝ) * x^k

private theorem sum_choose_le (m K : ℕ) (hm : m ≤ K) :
    ∑ k ∈ range (m+1), (K.choose k:ℝ) ≤ 2^K := by
  calc
    _ ≤ ∑ k ∈ range (K+1), (K.choose k:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
    _ = _ := by rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl

/-- Placing the scaled real root between successive integers bounds the
rounded variable appearing in the integer kernel. -/
theorem root_rounding {m n N : ℕ} (hm : 0 < m) (hn : 0 < n) (hN : 0 < N) :
    let u := (n:ℝ)^((m:ℝ)⁻¹)-1
    let v := ((Nat.nthRoot m (n*N^m)-N:ℕ):ℝ)/N
    0 ≤ v ∧ v ≤ u ∧ u-v ≤ 1/N := by
  let q := Nat.nthRoot m (n*N^m)
  let t := (n:ℝ)^((m:ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have hn' : N ≤ q := (Nat.le_nthRoot_iff hm.ne').mpr (Nat.le_mul_of_pos_left _ hn)
  have ht' : ((N:ℝ)*t)^m = (n*N^m:ℕ) := by
    rw [mul_pow, show t^m = (n:ℝ) from Real.rpow_inv_natCast_pow (by positivity) hm.ne']
    push_cast; ring
  have hlo : (q:ℝ) ≤ N*t := by
    apply le_of_pow_le_pow_left₀ hm.ne' (by positivity)
    rw [ht']; exact_mod_cast (Nat.pow_nthRoot_le (n := m) (a := n*N^m) (.inl hm.ne'))
  have hhi : (N:ℝ)*t < q+1 := by
    apply lt_of_pow_lt_pow_left₀ m (by positivity)
    rw [ht']; exact_mod_cast (Nat.lt_pow_nthRoot_add_one hm.ne' (n*N^m))
  change 0 ≤ ((q-N:ℕ):ℝ)/N ∧ ((q-N:ℕ):ℝ)/N ≤ t-1 ∧ t-1-((q-N:ℕ):ℝ)/N ≤ 1/N
  rw [Nat.cast_sub hn']
  have pos : (0:ℝ) < N := by exact_mod_cast hN
  refine ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn')) pos.le, ?_, ?_⟩
  · apply (div_le_iff₀ pos).mpr; nlinarith
  · field_simp; nlinarith

/-- The real binomial kernel is at most 2^K*n. Rounding its argument changes
it by at most 2^K*m*n/N, uniformly in n. -/
theorem kernel_bounds {m K n N : ℕ} (hm : 0 < m) (hmK : m ≤ K)
    (hn : 0 < n) (hN : 0 < N) :
    let u := (n:ℝ)^((m:ℝ)⁻¹)-1
    let v := ((Nat.nthRoot m (n*N^m)-N:ℕ):ℝ)/N
    0 ≤ binomialSum m K u ∧ binomialSum m K u ≤ 2^K*n ∧
      |binomialSum m K u-binomialSum m K v| ≤ 2^K*((m:ℝ)*n/N) := by
  let t := (n:ℝ)^((m:ℝ)⁻¹)
  let v := ((Nat.nthRoot m (n*N^m)-N:ℕ):ℝ)/N
  obtain ⟨hv,hvu,hdiff⟩ := root_rounding hm hn hN
  change 0 ≤ v at hv
  change v ≤ t-1 at hvu
  change t-1-v ≤ 1/(N:ℝ) at hdiff
  change 0 ≤ binomialSum m K (t-1) ∧ _ ≤ _ ∧ |_-binomialSum m K v| ≤ _
  have ht : 1 ≤ t := by linarith
  have hpow (j : ℕ) (hj : j ≤ m) : (t-1)^j ≤ (n:ℝ) := calc
    _ ≤ t^j := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ ≤ t^m := pow_le_pow_right₀ ht hj
    _ = _ := Real.rpow_inv_natCast_pow (by positivity) hm.ne'
  refine ⟨sum_nonneg (fun _ _ ↦ mul_nonneg (by positivity) (pow_nonneg (by linarith) _)), ?_, ?_⟩
  · calc
      _ ≤ ∑ k ∈ range (m+1), (K.choose k:ℝ)*n := by
        apply sum_le_sum; intro k hk; exact mul_le_mul_of_nonneg_left (hpow _ (by simpa using hk)) (by positivity)
      _ ≤ _ := by rw [← sum_mul]; gcongr; exact sum_choose_le m K hmK
  · unfold binomialSum
    rw [← sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ k ∈ range (m+1), (K.choose k:ℝ)*((m:ℝ)*n/N) := by
        apply sum_le_sum; intro k hk
        have hk' : k ≤ m := by simpa using hk
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (abs_pow_sub_pow_le (t-1) v k).trans
        rw [abs_of_nonneg (by linarith : 0 ≤ t-1-v), abs_of_nonneg (by linarith : 0 ≤ t-1),
          abs_of_nonneg hv, max_eq_left hvu]
        calc
          _ ≤ (1/(N:ℝ)) * m * n := by
            gcongr
            exact hpow _ (by omega)
          _ = _ := by ring
      _ ≤ _ := by rw [← sum_mul]; gcongr; exact sum_choose_le m K hmK

private theorem integer_polynomial_eval (m K N v : ℕ) (hN : 0 < N) :
    (↑(∑ k ∈ range (m+1), K.choose k * v^k * N^(m-k)) : ℝ) =
      (N:ℝ)^m*binomialSum m K ((v:ℝ)/N) := by
  unfold binomialSum
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ m := by simpa using hk
  have hn' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [div_pow]
  field_simp
  have hpow := pow_add (N:ℝ) (m-k) k
  rw [Nat.sub_add_cancel hk'] at hpow
  rw [hpow]
  ring

/-- Clearing the common denominator in the binomial polynomial gives exactly
the integer weight used in the score, with less than one unit of outer rounding. -/
theorem integer_weight_floor (m c n : ℕ) (hn : 0 < n) :
    let N := 16^m
    let v := ((Nat.nthRoot m (n*N^m)-N:ℕ):ℝ)/N
    let w := (N:ℝ)^3 * binomialSum m (3*m-c) v/(n:ℝ)^4
    (integerWeight m c n:ℝ) ≤ w ∧ w ≤ (integerWeight m c n:ℝ)+1 := by
  let N : ℕ := 16^m
  let v := Nat.nthRoot m (n*N^m)-N
  let U := N^3 * (∑ k ∈ range (m+1), (3*m-c).choose k * v^k * N^(m-k))
  let V := n^4*N^m
  have hN : 0 < N := by dsimp [N]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hp : (U:ℝ)/(V:ℝ) = (N:ℝ)^3*binomialSum m (3*m-c) ((v:ℝ)/N)/(n:ℝ)^4 := by
    dsimp only [U,V]
    rw [Nat.cast_mul,integer_polynomial_eval _ _ _ _ hN]
    push_cast
    field_simp
  change ((U/V:ℕ):ℝ) ≤ _ ∧ _ ≤ ((U/V:ℕ):ℝ)+1
  rw [← hp]
  refine ⟨Nat.cast_div_le, (div_le_iff₀ (by exact_mod_cast hV)).mpr ?_⟩
  exact_mod_cast (show U ≤ (U/V+1)*V by simpa [Nat.add_mul] using (Nat.lt_div_mul_add (a := U) hV).le)

noncomputable def realWeight (m K n : ℕ) : ℝ :=
  binomialSum m K ((n:ℝ)^((m:ℝ)⁻¹)-1)/(n:ℝ)^4

noncomputable def scaledWeight (m c n : ℕ) : ℝ :=
  if n ≤ 16^m then (integerWeight m c n:ℝ)/((16:ℝ)^m)^3 else 0

/-- A single pointwise bound covers the root rounding, the outer floor, and
the coefficients beyond the cutoff. The factor n^-2 can be summed using
the genuine (already proved) absolute convergence of the elliptic series. -/
theorem weight_error (m c n : ℕ) (hm : 0 < m) (hK : m ≤ 3*m-c) (hn : 0 < n) :
    |scaledWeight m c n-realWeight m (3*m-c) n| ≤
      ((2:ℝ)^(3*m-c)*((m:ℝ)+1)+1)/((16:ℝ)^m*(n:ℝ)^2) := by
  let K := 3*m-c
  let N : ℕ := 16^m
  have hN : 0 < N := by dsimp [N]; positivity
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  let u := (n:ℝ)^((m:ℝ)⁻¹)-1
  let v := ((Nat.nthRoot m (n*N^m)-N:ℕ):ℝ)/N
  obtain ⟨hu,hub,herr⟩ := kernel_bounds hm hK hn hN
  change 0 ≤ binomialSum m K u at hu
  change binomialSum m K u ≤ (2:ℝ)^K*n at hub
  change |binomialSum m K u-binomialSum m K v| ≤ (2:ℝ)^K*((m:ℝ)*n/N) at herr
  have cap : ((N:ℕ):ℝ) = (16:ℝ)^m := by simp [N]
  unfold scaledWeight realWeight
  rw [← cap]
  change |(if n ≤ N then (integerWeight m c n:ℝ)/(N:ℝ)^3 else 0) -
    binomialSum m K u/(n:ℝ)^4| ≤ ((2:ℝ)^K*((m:ℝ)+1)+1)/((N:ℝ)*n^2)
  by_cases hle : n ≤ N
  · rw [if_pos hle]
    obtain ⟨hl,hh⟩ := integer_weight_floor m c n hn
    change (integerWeight m c n:ℝ) ≤ (N:ℝ)^3*binomialSum m K v/(n:ℝ)^4 at hl
    change (N:ℝ)^3*binomialSum m K v/(n:ℝ)^4 ≤ (integerWeight m c n:ℝ)+1 at hh
    have hout : |(integerWeight m c n:ℝ)/(N:ℝ)^3-binomialSum m K v/(n:ℝ)^4| ≤ 1/(N:ℝ)^3 := by
      rw [abs_le]
      constructor <;> field_simp at hl hh ⊢ <;> nlinarith
    have hin : |binomialSum m K v/(n:ℝ)^4-binomialSum m K u/(n:ℝ)^4| ≤
        (2:ℝ)^K*((m:ℝ)*n/N)/(n:ℝ)^4 := by
      rw [← sub_div, abs_div, abs_of_pos (pow_pos hnr _), abs_sub_comm]
      gcongr
    apply (abs_sub_le _ (binomialSum m K v/(n:ℝ)^4) _).trans (add_le_add hout hin |>.trans ?_)
    have hn2 : (n:ℝ)^2 ≤ (N:ℝ)^2 := by gcongr
    have hsmall : 1/(N:ℝ)^3 ≤ 1/((N:ℝ)*n^2) := by
      apply one_div_le_one_div_of_le (by positivity)
      calc (N:ℝ)*n^2 ≤ N*(N:ℝ)^2 := by gcongr
           _ = _ := by ring
    have hmain : (2:ℝ)^K*((m:ℝ)*n/N)/(n:ℝ)^4 ≤ (2:ℝ)^K*m/((N:ℝ)*n^2) := by
      have hc : (2:ℝ)^K*m ≤ (2:ℝ)^K*m*n := le_mul_of_one_le_right (by positivity) hn1
      calc
        _ = ((2:ℝ)^K*m)/((N:ℝ)*n^3) := by field_simp
        _ ≤ ((2:ℝ)^K*m*n)/((N:ℝ)*n^3) := by gcongr
        _ = _ := by field_simp
    apply (add_le_add hsmall hmain).trans
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [pow_pos (by norm_num : (0:ℝ)<2) K]
  · rw [if_neg hle, zero_sub, abs_neg, abs_of_nonneg (div_nonneg hu (by positivity))]
    have hle' : (N:ℝ) ≤ n := by exact_mod_cast (le_of_lt (lt_of_not_ge hle))
    calc
      _ ≤ (2:ℝ)^K*n/(n:ℝ)^4 := by gcongr
      _ = (2:ℝ)^K/((n:ℝ)*n^2) := by field_simp
      _ ≤ (2:ℝ)^K/((N:ℝ)*n^2) := by gcongr
      _ ≤ _ := by gcongr; nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) K) (Nat.cast_nonneg (α := ℝ) m)]

end BSDRankSampling

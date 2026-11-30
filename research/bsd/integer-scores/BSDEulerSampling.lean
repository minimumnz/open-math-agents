import BSDScoreWeights

/-! Integer sampling for actual Hasse--Weil coefficients. -/

namespace BSDRankSampling

open Filter Finset BSDNewtonSampling
open scoped Topology fwdDiff

private theorem hasSum_extrapolate {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (m K : ℕ)
    (h : ∀ j : ℕ, j ≤ m → HasSum (fun n ↦ f n j) (g j)) :
    HasSum (fun n ↦ extrapolate m K (f n)) (extrapolate m K g) := by
  simp only [extrapolate, fwdDiff_iter_eq_sum_shift, nsmul_eq_mul (α := ℂ), mul_one, zero_add]
  apply hasSum_sum
  intro k hk
  apply HasSum.mul_left
  apply hasSum_sum
  intro j hj
  apply HasSum.const_smul
  exact h j (by simp at hk hj; omega)

private theorem geometric_coefficient (m K n : ℕ) (hn : 0 < n) (a : ℂ) :
    extrapolate m K (fun z ↦ a/(n:ℂ)^((4:ℂ)-z/m)) =
      a * (realWeight m K n:ℂ) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let φ : AddChar ℂ ℂ := ⟨fun z ↦ (n:ℂ)^(z/m), by simp,
    fun z w ↦ by rw [add_div, Complex.cpow_add _ _ hn']⟩
  have hφ : φ 1 = (((n:ℝ)^((m:ℝ)⁻¹):ℝ):ℂ) := by
    change (n:ℂ)^(1/(m:ℂ)) = _
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; simp [one_div]
  have hfun : (fun z : ℂ ↦ a/(n:ℂ)^((4:ℂ)-z/m)) = (a/(n:ℂ)^4) • (φ : ℂ → ℂ) := by
    ext z
    change a/(n:ℂ)^((4:ℂ)-z/m) = (a/(n:ℂ)^4)*((n:ℂ)^(z/m))
    rw [Complex.cpow_sub _ _ hn', show (n:ℂ)^(4:ℂ) = (n:ℂ)^4 by norm_cast]
    simp only [div_div_eq_mul_div]; ring
  rw [hfun]
  unfold extrapolate
  simp only [fwdDiff_iter_const_smul, Pi.smul_apply, fwdDiff_addChar_eq, hφ,
    AddChar.map_zero_eq_one, mul_one, smul_eq_mul, nsmul_eq_mul]
  unfold realWeight binomialSum
  push_cast
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro k _
  ring

private theorem grid_hasSum (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    {L : ℂ → ℂ} (hL : HasseWeil.HasAnalyticContinuation E L) (m K : ℕ) (hm : 0 < m) :
    HasSum (fun j : ℕ ↦ (E.LFunction (j+1):ℂ) * (realWeight m K (j+1):ℂ))
      (extrapolate m K (fun z ↦ L (4-z/m))) := by
  have h (k : ℕ) (hk : k ≤ m) :
      HasSum (fun j : ℕ ↦ (E.LFunction (j+1):ℂ)/((j+1:ℕ):ℂ)^((4:ℂ)-(k:ℂ)/m))
        (L (4-(k:ℂ)/m)) := by
    let s : ℂ := 4-(k:ℂ)/m
    have hre : 3/2 < s.re := by
      have he : s = ((4-(k:ℝ)/m:ℝ):ℂ) := by push_cast; rfl
      rw [he,Complex.ofReal_re]
      have hkm : (k:ℝ)/m ≤ 1 := (div_le_one (by exact_mod_cast hm)).mpr (by exact_mod_cast hk)
      linarith
    rw [show L (4-(k:ℂ)/m) = E.LSeries s from hL.2 _ hre]
    have hs := (BSDResearch.LSeriesSummable_of_three_halves_lt_re E hre).hasSum
    have ht := (hasSum_nat_add_iff' 1).mpr hs
    simpa only [sum_range_one,LSeries.term_zero,sub_zero,
      LSeries.term_of_ne_zero (Nat.succ_ne_zero _),Function.comp_apply,
      WeierstrassCurve.LSeries, LSeries, s] using ht
  have ht := hasSum_extrapolate
    (f := fun j z ↦ (E.LFunction (j+1):ℂ)/((j+1:ℕ):ℂ)^((4:ℂ)-z/m))
    (g := fun z ↦ L (4-z/m)) m K h
  exact ht.congr_fun (fun j ↦ (geometric_coefficient m K (j+1) (by omega) _).symm)

private theorem score_hasSum (a : ℕ → ℤ) (m c : ℕ) :
    HasSum (fun j : ℕ ↦ (a (j+1):ℂ)*(scaledWeight m c (j+1):ℂ))
      ((score a m c:ℂ)/((16:ℂ)^m)^3) := by
  have he : ∀ j ∉ range (16^m), (a (j+1):ℂ)*(scaledWeight m c (j+1):ℂ) = 0 := by
    intro j hj
    simp only [mem_range,not_lt] at hj
    simp [scaledWeight, show ¬ j+1 ≤ 16^m by omega]
  convert (hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) he) using 1
  unfold score
  push_cast
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  simp only [scaledWeight, if_pos (show j+1 ≤ 16^m from mem_range.mp hj)]
  push_cast
  ring

private theorem coeff_summable_two (E : WeierstrassCurve.Affine ℚ) :
    Summable (fun j : ℕ ↦ ‖(E.LFunction (j+1):ℂ)‖/((j+1:ℕ):ℝ)^2) := by
  have hs := (BSDResearch.LSeriesSummable_of_three_halves_lt_re E (s := 2) (by norm_num)).norm
  have ht := (summable_nat_add_iff 1).mpr hs
  simpa only [LSeries.norm_term_eq, if_neg (Nat.succ_ne_zero _), Complex.re_ofNat,
    Real.rpow_two,Function.comp_apply] using ht

/-- The total truncation and rounding error is controlled by the absolute
coefficient mass at s=2, already available for every rational curve. -/
theorem score_extrapolate_error (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    {L : ℂ → ℂ} (hL : HasseWeil.HasAnalyticContinuation E L)
    (m c : ℕ) (hm : 0 < m) (hK : m ≤ 3*m-c) :
    ‖(score E.LFunction m c:ℂ)/((16:ℂ)^m)^3 -
      extrapolate m (3*m-c) (fun z ↦ L (4-z/m))‖ ≤
      ((2:ℝ)^(3*m-c)*((m:ℝ)+1)+1)/(16:ℝ)^m *
        ∑' j : ℕ, ‖(E.LFunction (j+1):ℂ)‖/((j+1:ℕ):ℝ)^2 := by
  let K := 3*m-c
  let b := fun j : ℕ ↦ ‖(E.LFunction (j+1):ℂ)‖/((j+1:ℕ):ℝ)^2
  let C := ((2:ℝ)^K*((m:ℝ)+1)+1)/(16:ℝ)^m
  have hb : Summable b := coeff_summable_two E
  have hs := (score_hasSum E.LFunction m c).sub (grid_hasSum E hL m K hm)
  rw [← hs.tsum_eq]
  apply (norm_tsum_le_tsum_norm hs.summable.norm).trans
  rw [show ((2:ℝ)^(3*m-c)*((m:ℝ)+1)+1)/(16:ℝ)^m = C by rfl, ← tsum_mul_left]
  apply hs.summable.norm.tsum_le_tsum _ (hb.mul_left C)
  intro j
  simp only [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (weight_error m c (j+1) hm hK (by omega)) (norm_nonneg _)).trans
  apply le_of_eq
  dsimp [C,b,K]
  ring

private theorem error_prefactor (m c : ℕ) :
    ((2:ℝ)^(3*m-c)*((m:ℝ)+1)+1)/(16:ℝ)^m ≤ ((m:ℝ)+2)*(1/2:ℝ)^m := by
  have hp : (2:ℝ)^(3*m-c) ≤ 8^m := by
    rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hu : 1 ≤ (8:ℝ)^m := one_le_pow₀ (by norm_num)
  rw [show (1/2:ℝ)=(8:ℝ)/16 by norm_num, div_pow, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ (m:ℝ)+1 by positivity)]

/-- The rounded integer score approximates the value at 1+c/m with error smaller
than every inverse power of m, unconditionally given the entire continuation. -/
theorem score_approximates (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    {L : ℂ → ℂ} (hL : HasseWeil.HasAnalyticContinuation E L)
    (c : ℕ) (hc : c ∈ ({1,2}:Finset ℕ)) (r : ℕ) :
    Tendsto (fun m : ℕ ↦ (m:ℂ)^r *
      ((score E.LFunction m c : ℂ)/((16:ℂ)^m)^3 - L (1+c/m))) atTop (𝓝 0) := by
  obtain ⟨M,hM,hbound⟩ := entire_extrapolation L (fun z ↦ (hL.1 z).differentiableAt)
  let B := ∑' j : ℕ, ‖(E.LFunction (j+1):ℂ)‖/((j+1:ℕ):ℝ)^2
  have hB : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
  have hpow (k : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one k
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  have hsmall := tendsto_pow_const_mul_const_pow_of_lt_one r
    (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : (1/8:ℝ) < 1)
  have ht : Tendsto (fun m : ℕ ↦ (m:ℝ)^r*(((m:ℝ)+2)*(1/2:ℝ)^m*B + M*(1/8:ℝ)^m)) atTop (𝓝 0) := by
    convert (((hpow (r+1)).add ((hpow r).const_mul 2)).mul_const B).add (hsmall.const_mul M) using 1
    · ext m; rw [pow_succ]; ring
    · ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall (fun _ ↦ norm_nonneg _))
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hk : m ≤ 3*m-c := by simp only [Finset.mem_insert, Finset.mem_singleton] at hc; omega
  have hc' : c ≤ 3*m := by simp only [Finset.mem_insert, Finset.mem_singleton] at hc; omega
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have he : (4:ℂ)-((3*m-c:ℕ):ℂ)/m = 1+c/m := by
    rw [Nat.cast_sub hc']; push_cast; field_simp; ring
  have h := hbound m (3*m-c) (by omega) hk (Nat.sub_le _ _)
  rw [he] at h
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (extrapolate m (3*m-c) (fun z ↦ L (4-z/m))) _).trans
  exact add_le_add ((score_extrapolate_error E hL m c (by omega) hk).trans
    (mul_le_mul_of_nonneg_right (error_prefactor _ _) hB)) h

/-- With entire continuation, weak BSD for E is equivalent to one integer
comparison at arbitrarily large indices. No approximation hypothesis remains. -/
theorem weakBSD_iff_integer_scores (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    {L : ℂ → ℂ} (hL : HasseWeil.HasAnalyticContinuation E L) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      ∃ᶠ m in atTop,
        4 * |score E.LFunction m 2 - score E.LFunction m 1 * 2^Module.finrank ℤ E.Point| <
          |score E.LFunction m 1| * 2^Module.finrank ℤ E.Point :=
  weakBSD_iff_score_window E hL (score_approximates E hL)

end BSDRankSampling

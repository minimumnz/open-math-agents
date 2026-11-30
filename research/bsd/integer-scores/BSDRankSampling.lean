import BSDEulerInverse

/-! Recovering the central analytic order from two sequences of values. -/

namespace BSDRankSampling

open Filter
open scoped Topology

private theorem sample_tendsto (c : ℂ) :
    Tendsto (fun m : ℕ ↦ 1 + c / (m : ℂ)) atTop (𝓝 1) := by
  simpa [div_eq_mul_inv] using
    (tendsto_const_nhds (x := (1:ℂ))).add
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul c)

private theorem scaled_samples {L : ℂ → ℂ} (hL : AnalyticAt ℂ L 1) {r : ℕ}
    (hr : analyticOrderAt L 1 = r) :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ c : ℂ,
      Tendsto (fun m : ℕ ↦ (m:ℂ)^r * L (1+c/m)) atTop (𝓝 (c^r*u)) := by
  obtain ⟨g,hg,hg0,heq⟩ := hL.analyticOrderAt_eq_natCast.mp hr
  refine ⟨g 1,hg0,fun c ↦ ?_⟩
  apply ((hg.continuousAt.tendsto.comp (sample_tendsto c)).const_mul (c^r)).congr'
  filter_upwards [(sample_tendsto c).eventually heq, eventually_gt_atTop (0:ℕ)] with m he hm
  rw [he, smul_eq_mul, add_sub_cancel_left]
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← mul_assoc, ← mul_pow, show (m:ℂ) * (c/m) = c by field_simp]
  rfl

/-- Errors negligible against every inverse power preserve the dyadic ratio, even
when the central order and leading coefficient are unknown. -/
theorem approximate_ratio {L : ℂ → ℂ} (hL : AnalyticAt ℂ L 1) {r : ℕ}
    (hr : analyticOrderAt L 1 = r) (A B : ℕ → ℂ)
    (hA : Tendsto (fun m : ℕ ↦ (m:ℂ)^r * (A m - L (1+1/m))) atTop (𝓝 0))
    (hB : Tendsto (fun m : ℕ ↦ (m:ℂ)^r * (B m - L (1+2/m))) atTop (𝓝 0)) :
    Tendsto (fun m ↦ B m / A m) atTop (𝓝 ((2:ℂ)^r)) := by
  obtain ⟨u,hu,h⟩ := scaled_samples hL hr
  have ha : Tendsto (fun m : ℕ ↦ (m:ℂ)^r * A m) atTop (𝓝 u) := by
    simpa [mul_sub] using hA.add (h 1)
  have hb : Tendsto (fun m : ℕ ↦ (m:ℂ)^r * B m) atTop (𝓝 ((2:ℂ)^r*u)) := by
    simpa [mul_sub] using hB.add (h 2)
  apply (show Tendsto _ atTop (𝓝 ((2:ℂ)^r)) from by simpa [hu] using hb.div ha hu).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact mul_div_mul_left _ _ (pow_ne_zero r (by exact_mod_cast hm.ne'))

/-- The dyadic powers lie outside one another's closed relative quarter-windows. -/
theorem dyadic_gap {a b : ℕ} (hab : a ≠ b) :
    (2:ℝ)^b / 2 ≤ |(2:ℝ)^a - 2^b| := by
  rcases lt_or_gt_of_ne hab with h | h
  · have hp : (2:ℝ)^(a+1) ≤ 2^b := pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ] at hp
    exact le_trans (by linarith) (neg_le_abs ((2:ℝ)^a-2^b))
  · have hp : (2:ℝ)^(b+1) ≤ 2^a := pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ] at hp
    exact le_trans (by linarith [pow_pos (by norm_num : (0:ℝ)<2) b]) (le_abs_self _)

/-- Disjoint windows convert a limit into an exact criterion involving arbitrarily
large indices, with no effective threshold for stabilization assumed. -/
theorem frequent_window {q : ℕ → ℝ} {a b : ℕ}
    (hq : Tendsto q atTop (𝓝 ((2:ℝ)^a))) :
    (∃ᶠ m in atTop, |q m - (2:ℝ)^b| < 2^b/4) ↔ a = b := by
  constructor
  · intro h
    by_contra hn
    have hg := dyadic_gap hn
    have ht : Tendsto (fun m ↦ |q m - (2:ℝ)^b|) atTop (𝓝 |(2:ℝ)^a-2^b|) :=
      (hq.sub_const _).abs
    have he := ht.eventually_const_lt (show (2:ℝ)^b/4 < |(2:ℝ)^a-2^b| by
      linarith [pow_pos (by norm_num : (0:ℝ)<2) b])
    exact h (he.mono fun _ hm hh ↦ (not_lt_of_ge hm.le) hh)
  · rintro rfl
    have ht := (hq.sub_const ((2:ℝ)^a)).abs
    simp only [sub_self, abs_zero] at ht
    exact (ht.eventually_lt_const (by positivity : (0:ℝ)<2^a/4)).frequently

/-- The strict window is an integer comparison, including when its denominator is zero. -/
theorem integer_window (a b : ℤ) (r : ℕ) :
    4*|b-a*2^r| < |a| *2^r ↔ |(b:ℝ)/(a:ℝ)-(2:ℝ)^r| < 2^r/4 := by
  by_cases h : a = 0
  · subst a
    simp only [Int.cast_zero, div_zero, zero_mul, sub_zero, abs_zero, zero_sub, abs_neg]
    rw [abs_of_pos (pow_pos (by norm_num : (0:ℝ)<2) r)]
    constructor <;> intro hf
    · linarith [abs_nonneg b]
    · linarith [pow_pos (by norm_num : (0:ℝ)<2) r]
  · have ha : (a:ℝ) ≠ 0 := by exact_mod_cast h
    rw [div_sub' ha, abs_div, div_lt_div_iff₀ (abs_pos.mpr ha) (by norm_num)]
    rw [mul_comm |(b:ℝ)-a*2^r| 4, mul_comm ((2:ℝ)^r)]
    exact_mod_cast Iff.rfl

/-- The weight for one Dirichlet coefficient, computed entirely in the naturals. -/
def integerWeight (m c n : ℕ) : ℕ :=
  let N := 16^m
  let v := Nat.nthRoot m (n*N^m) - N
  N^3 * (∑ k ∈ Finset.range (m+1), (3*m-c).choose k * v^k * N^(m-k)) / (n^4*N^m)

/-- Euler coefficients through 16^m suffice for the two signed integer scores. -/
def score (a : ℕ → ℤ) (m c : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (16^m), a (j+1) * (integerWeight m c (j+1):ℤ)

/-- Kernel-checked reduction to a recurrent inequality on the actual finite integer
scores. The analytic hypotheses quantify the approximation error, with no rank in them. -/
theorem weakBSD_iff_score_window (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    {L : ℂ → ℂ} (hL : HasseWeil.HasAnalyticContinuation E L)
    (herr : ∀ (c : ℕ), c ∈ ({1,2}:Finset ℕ) → ∀ r : ℕ,
      Tendsto (fun m : ℕ ↦ (m:ℂ)^r *
        ((score E.LFunction m c : ℂ)/((16:ℂ)^m)^3 - L (1+c/m))) atTop (𝓝 0)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      ∃ᶠ m in atTop,
        4*|score E.LFunction m 2 - score E.LFunction m 1 * 2^Module.finrank ℤ E.Point| <
          |score E.LFunction m 1| *2^Module.finrank ℤ E.Point := by
  obtain ⟨a,ha⟩ := BSDEulerInverse.analyticContinuation_order E hL 1
  have han : analyticOrderAt L 1 = a := by
    apply (ENat.map_natCast_inj (α := ℤ)).mp
    rw [← (hL.1 1).meromorphicOrderAt_eq, ENat.map_natCast, ha]; rfl
  have hr := approximate_ratio (hL.1 1) han _ _ (by simpa using herr 1 (by simp) a)
      (by simpa using herr 2 (by simp) a)
  let q (m : ℕ) : ℝ := (score E.LFunction m 2 : ℝ)/(score E.LFunction m 1 : ℝ)
  have hc : Tendsto (fun m ↦ (q m : ℂ)) atTop (𝓝 ((2:ℂ)^a)) := by
    apply hr.congr
    intro m
    dsimp [q]
    push_cast
    field_simp
  have hq : Tendsto q atTop (𝓝 ((2:ℝ)^a)) := by
    simpa only [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Function.comp_def, Complex.ofReal_re]
      using Complex.continuous_re.continuousAt.tendsto.comp hc
  rw [Filter.frequently_congr (.of_forall fun m ↦ integer_window _ _ _),
    frequent_window (q := q) hq]
  constructor
  · rintro ⟨M,hM,hm⟩
    have hmatch := meromorphicOrderAt_congr ((hL.hasMeromorphicContinuation.unique hM) 1)
    rw [ha,hm] at hmatch
    exact_mod_cast hmatch
  · intro heq
    exact ⟨L,hL.hasMeromorphicContinuation,by simpa [heq] using ha⟩

end BSDRankSampling

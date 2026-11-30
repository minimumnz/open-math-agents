import BSDAbsoluteConvergence

/-!
# The reciprocal and logarithmic derivative of the elliptic L-series

The prerequisite is the merged proof of weakBSD.R1.H3.R1.H1 (git blob
d2a2e046bc82bc8631d395689dc17d3f73e690a9), containing the Hasse bound
and the absolute-convergence work of the contributors credited there.
The verification script builds that unmodified proof as BSDAbsoluteConvergence.
The last theorem expresses weak BSD as a limit of a continuation of a Dirichlet
series whose coefficients vanish away from prime powers.
-/

open Filter ArithmeticFunction WeierstrassCurve NumberField IsDedekindDomain

open scoped Topology

namespace BSDEulerInverse

/-- Invert simultaneous local Euler factors, taking the limit coefficient by coefficient. -/
theorem eulerProduct_mul_inverse {ι : Type*} (q : ι → ℕ) [Northcott q]
    (P Q : ι → PowerSeries ℤ)
    (hP : ∀ i, (P i).constantCoeff = 1) (hQ : ∀ i, (Q i).constantCoeff = 1)
    (hinv : ∀ i, P i * Q i = 1) :
    eulerProduct (fun i ↦ ofPowerSeries (q i) (P i)) *
    eulerProduct (fun i ↦ ofPowerSeries (q i) (Q i)) = 1 := by
  classical
  let A i := ofPowerSeries (q i) (P i)
  let B i := ofPowerSeries (q i) (Q i)
  have hp (s : Finset ι) : (∏ i ∈ s, A i) * (∏ i ∈ s, B i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    simp only [A, B, ← map_mul, hinv, map_one]
  ext n
  have hA := tendsTo_eulerProduct_ofPowerSeries q P hP
  have hB := tendsTo_eulerProduct_ofPowerSeries q Q hQ
  have he : ∀ᶠ s : Finset ι in atTop, ∀ ij ∈ n.divisorsAntidiagonal,
      (∏ i ∈ s, A i) ij.1 = eulerProduct A ij.1 ∧ (∏ i ∈ s, B i) ij.2 = eulerProduct B ij.2 :=
    (eventually_all_finset _).2 fun ij _ ↦ (hA ij.1).and (hB ij.2)
  obtain ⟨s, hs⟩ := he.exists
  change (eulerProduct A * eulerProduct B) n = _
  rw [← hp s, mul_apply, mul_apply]
  exact Finset.sum_congr rfl fun ij hij ↦ congrArg₂ (· * ·) (hs ij hij).1.symm (hs ij hij).2.symm

section Local

variable {R V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field V] [Algebra R V] [IsFractionRing R V]

private theorem denominator_constant (W : WeierstrassCurve V) :
    PowerSeries.constantCoeff (W.localPolynomial R : PowerSeries ℤ) = 1 := by
  classical
  unfold localPolynomial
  split_ifs <;> simp

variable [Finite (IsLocalRing.ResidueField R)]

theorem denominator_bound (W : WeierstrassCurve V) (m : ℕ) :
    |(((W.localPolynomial R).coeff m : ℤ) : ℝ)| ≤
      (2 * Real.sqrt (Nat.card (IsLocalRing.ResidueField R)))^m := by
  classical
  let k := IsLocalRing.ResidueField R
  let q := Nat.card k
  let C := (W.minimal R).reduction R
  let a : ℤ := (q : ℤ) + 1 - Nat.card C.toAffine.Point
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.card_pos (α := k)
  have hr : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq
  have hsq := Real.sq_sqrt (show 0 ≤ (q : ℝ) by positivity)
  change _ ≤ (2 * Real.sqrt q)^m
  by_cases hg : (W.minimal R).HasGoodReduction R
  · let : Fintype k := Fintype.ofFinite k
    let : C.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    have h : a ^ 2 ≤ 4 * (q : ℤ) :=
      MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound C
    have h' : (a : ℝ)^2 ≤ 4*(q : ℝ) := by exact_mod_cast h
    have ha : |(a : ℝ)| ≤ 2 * Real.sqrt q := by
      nlinarith [sq_abs (a : ℝ), abs_nonneg (a : ℝ), Real.sqrt_nonneg (q : ℝ)]
    have he : W.localPolynomial R = 1 - Polynomial.C a * Polynomial.X +
        Polynomial.C (q : ℤ) * Polynomial.X ^ 2 := if_pos hg
    rw [he]
    rcases m with _ | _ | _ | m
    all_goals simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
    all_goals simp <;> first | positivity | linarith
  · unfold localPolynomial
    rw [if_neg hg]
    split_ifs <;> rcases m with _ | _ | m <;>
      simp [Polynomial.coeff_one, Polynomial.coeff_X] <;> first | positivity | linarith

end Local

variable {K : Type*} [Field K] [NumberField K]

noncomputable def inverseCoeffs (W : WeierstrassCurve K) : ArithmeticFunction ℤ :=
  eulerProduct fun v : HeightOneSpectrum (𝓞 K) ↦
    ofPowerSeries v.asIdeal.absNorm
      (((W.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)) : PowerSeries ℤ)

theorem mul_inverseCoeffs (W : WeierstrassCurve K) : W.LFunction * inverseCoeffs W = 1 := by
  classical
  let : Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦ v.asIdeal.absNorm) := by
    simpa only [BSDResearch.local_card_eq_norm] using BSDResearch.local_card_northcott (K := K)
  unfold LFunction localEulerFactor inverseCoeffs
  simp only [BSDResearch.local_card_eq_norm]
  apply eulerProduct_mul_inverse
  · intro v
    simp [localPowerSeries]
  · intro v
    exact denominator_constant _
  · intro v
    exact PowerSeries.invOfUnit_mul _ 1 (denominator_constant _)

theorem inverse_summable (W : WeierstrassCurve K) {s : ℂ} (hs : 3/2 < s.re) :
    LSeriesSummable ((↑) ∘ inverseCoeffs W) s := by
  apply BSDResearch.eulerProduct_summable_of_hasse _ (fun v ↦ denominator_constant _) _ hs
  intro v m
  let : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  rw [← BSDResearch.local_card_eq_norm v]
  rw [Polynomial.coeff_coe]
  exact denominator_bound (R := v.adicCompletionIntegers K) (W.baseChange (v.adicCompletion K)) m

theorem LSeries_mul_inverse (W : WeierstrassCurve K) {s : ℂ} (hs : 3/2 < s.re) :
    W.LSeries s * LSeries ((↑) ∘ inverseCoeffs W) s = 1 := by
  have h := ArithmeticFunction.LSeries_mul' (f := (W.LFunction : ArithmeticFunction ℂ))
    (g := (inverseCoeffs W : ArithmeticFunction ℂ))
    (BSDResearch.LSeriesSummable_of_three_halves_lt_re W hs) (inverse_summable W hs)
  refine h.symm.trans ?_
  rw [← intCoe_mul, mul_inverseCoeffs, intCoe_one, one_eq_delta, LSeries_delta]
  rfl

theorem LSeries_ne_zero (W : WeierstrassCurve K) {s : ℂ} (hs : 3/2 < s.re) :
    W.LSeries s ≠ 0 := by
  intro hz
  simpa [hz] using LSeries_mul_inverse W hs

/-- A meromorphic continuation has finite order at every point, including possible poles. -/
theorem continuation_order_ne_top (W : WeierstrassCurve K) {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation W L) (z : ℂ) :
    meromorphicOrderAt L z ≠ ⊤ := by
  have hright : ∀ᶠ s in 𝓝[≠] (2 : ℂ), L s ≠ 0 :=
    Filter.eventually_of_mem (nhdsWithin_le_nhds <| (Complex.isOpen_re_gt (3 / 2)).mem_nhds
      (by norm_num)) fun s hs ↦ (hL.2 s hs) ▸ LSeries_ne_zero W hs
  apply hL.1.exists_meromorphicOrderAt_ne_top_iff_forall.1 _ z
  exact ⟨2, fun h ↦ (hright.and (meromorphicOrderAt_eq_top_iff.1 h)).exists.elim
    fun _ h ↦ h.1 h.2⟩

/-- Entire continuation supplies the finite natural order required by weakBSD.R3.H1. -/
theorem analyticContinuation_order (W : WeierstrassCurve K) {L : ℂ → ℂ}
    (hL : HasseWeil.HasAnalyticContinuation W L) (z : ℂ) :
    ∃ n : ℕ, meromorphicOrderAt L z = n := by
  have h := continuation_order_ne_top W hL.hasMeromorphicContinuation z
  rw [(hL.1 z).meromorphicOrderAt_eq] at h ⊢
  cases he : analyticOrderAt L z with
  | top => simp [he] at h
  | coe n => exact ⟨n, by simp⟩

/-- Coefficients for the negative logarithmic derivative, as a Dirichlet convolution. -/
noncomputable def logDerivativeCoeffs (W : WeierstrassCurve K) : ℕ → ℂ :=
  LSeries.convolution (LSeries.logMul ((↑) ∘ W.LFunction)) ((↑) ∘ inverseCoeffs W)

theorem logDerivative_series (W : WeierstrassCurve K) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (logDerivativeCoeffs W) s ∧
    LSeries (logDerivativeCoeffs W) s = -logDeriv W.LSeries s := by
  have hab := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (f := (Int.cast : ℤ → ℂ) ∘ W.LFunction) (x := 3/2)
    (fun y hy ↦ BSDResearch.LSeriesSummable_of_three_halves_lt_re W (s := (y : ℂ)) hy)
  have hs' := hab.trans_lt (EReal.coe_lt_coe_iff.mpr hs)
  have hl := LSeriesSummable_logMul_of_lt_re hs'
  have hi := inverse_summable W hs
  refine ⟨hl.convolution hi, ?_⟩
  have hd : deriv W.LSeries s = -LSeries (LSeries.logMul ((↑) ∘ W.LFunction)) s :=
    LSeries_deriv hs'
  rw [logDerivativeCoeffs, LSeries_convolution' hl hi, logDeriv_apply, hd, neg_div, neg_neg]
  apply (eq_div_iff (LSeries_ne_zero W hs)).2
  rw [mul_assoc, mul_comm (LSeries ((↑) ∘ inverseCoeffs W) s), LSeries_mul_inverse W hs, mul_one]

/-- The coefficient of the simple pole of the logarithmic derivative is the
integer order. Punctured neighborhoods allow arbitrary values at isolated points. -/
theorem logDeriv_residue {L : ℂ → ℂ} {x : ℂ} {n : ℤ} (hL : MeromorphicAt L x)
    (hn : meromorphicOrderAt L x = n) :
    Tendsto (fun s ↦ (s-x) * logDeriv L s) (𝓝[≠] x) (𝓝 (n : ℂ)) := by
  obtain ⟨g, hga, hg0, hg⟩ := (meromorphicOrderAt_eq_int_iff hL).1 hn
  have hcont : ContinuousAt (logDeriv g) x :=
    hga.deriv.continuousAt.div hga.continuousAt hg0
  have hlim : ContinuousAt (fun s : ℂ ↦ (n : ℂ) + (s-x)*logDeriv g s) x := by fun_prop
  have ht : Tendsto (fun s : ℂ ↦ (n : ℂ) + (s-x)*logDeriv g s) (𝓝[≠] x) (𝓝 (n : ℂ)) := by
    simpa only [sub_self, zero_mul, add_zero] using hlim.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  apply ht.congr'
  filter_upwards [logDeriv_congr_nhdsNE hg, eventually_mem_nhdsWithin,
    hga.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hga.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds] with s he hmem ha hgz
  have hx : s-x ≠ 0 := by simpa [sub_eq_zero] using hmem
  change logDeriv L s = logDeriv (fun z ↦ (z-x)^n * g z) s at he
  rw [he, logDeriv_mul (f := fun z : ℂ ↦ (z-x)^n) (g := g) s (zpow_ne_zero _ hx) hgz (by fun_prop (disch := exact Or.inl hx)) ha.differentiableAt,
    logDeriv_fun_zpow (f := fun z : ℂ ↦ z-x) (by fun_prop)]
  simp [logDeriv_apply, field]

/-- For a given meromorphic continuation the limit on the left is exactly
the arithmetic statement that remains to be proved in weak BSD. -/
theorem weakBSD_iff_logDeriv_limit (E : WeierstrassCurve.Affine ℚ)
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      Tendsto (fun s ↦ (s-1) * logDeriv L s) (𝓝[≠] 1) (𝓝 (Module.finrank ℤ E.Point : ℂ)) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (continuation_order_ne_top E hL 1)
  have ht := logDeriv_residue (hL.1 1) hn.symm
  constructor
  · rintro ⟨M, hM, horder⟩
    apply logDeriv_residue (n := (Module.finrank ℤ E.Point : ℤ)) (hL.1 1)
    rw [meromorphicOrderAt_congr (hL.unique hM 1), horder]
    rfl
  · intro h
    have hcast := tendsto_nhds_unique ht h
    have heq : n = (Module.finrank ℤ E.Point : ℤ) := by exact_mod_cast hcast
    exact ⟨L, hL, by rw [← hn, heq]; rfl⟩


/-- The logarithmic derivative of a multiplicative Dirichlet series lives on
prime powers. Over the dual numbers, the coefficient of ε in f(n)(1+ε log n)
records the logarithmic weight. Multiplying by the untwisted inverse makes
the constant coefficient vanish at every n > 1. -/
theorem convolution_log_support (f g : ArithmeticFunction ℂ)
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) (hi : f*g = 1) (n : ℕ)
    (hn : ¬IsPrimePow n) : LSeries.convolution (LSeries.logMul f) g n = 0 := by
  let A : ArithmeticFunction (TrivSqZeroExt ℂ ℂ) :=
    ⟨fun k ↦ ⟨f k, Complex.log k * f k⟩, by simp; rfl⟩
  let B : ArithmeticFunction (TrivSqZeroExt ℂ ℂ) :=
    ⟨fun k ↦ ⟨g k, 0⟩, by simp; rfl⟩
  have hA : A.IsMultiplicative := by
    constructor
    · apply TrivSqZeroExt.ext
      · exact hf.1
      · change Complex.log ((1 : ℕ) : ℂ) * f 1 = 0
        simp
    · intro a b hab
      by_cases h0 : a = 0
      · subst a; simp
      by_cases h1 : b = 0
      · subst b; simp
      have hlog : Complex.log (↑(a*b) : ℂ) = Complex.log a + Complex.log b := by
        rw [← Complex.natCast_log (n := a*b), ← Complex.natCast_log (n := a), ← Complex.natCast_log (n := b), Nat.cast_mul,
          Real.log_mul (Nat.cast_ne_zero.mpr h0) (Nat.cast_ne_zero.mpr h1), Complex.ofReal_add]
      apply TrivSqZeroExt.ext
      · exact hf.2 hab
      · change Complex.log (↑(a*b) : ℂ) * f (a*b) =
          f a * (Complex.log b * f b) + (Complex.log a * f a) * f b
        rw [hlog, hf.2 hab]
        ring
  have hB : B.IsMultiplicative := by
    constructor
    · exact TrivSqZeroExt.ext hg.1 rfl
    · intro a b hab
      apply TrivSqZeroExt.ext
      · exact hg.2 hab
      · change 0 = g a * 0 + 0 * g b
        ring
  have hc (k : ℕ) : ((A*B) k).fst = (1 : ArithmeticFunction ℂ) k := by
    rw [← hi, mul_apply, mul_apply, TrivSqZeroExt.fst_sum]
    rfl
  have hd (k : ℕ) : ((A*B) k).snd = LSeries.convolution (LSeries.logMul f) g k := by
    rw [mul_apply, TrivSqZeroExt.snd_sum, LSeries.convolution_def]
    apply Finset.sum_congr rfl
    intro ij _
    change f ij.1 * 0 + (Complex.log ij.1 * f ij.1) * g ij.2 = _
    simp [LSeries.logMul]
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk => exact (hn ⟨p, k, hp.prime, hk, rfl⟩).elim
  | zero => simp
  | one => simp [LSeries.convolution_def, LSeries.logMul]
  | coprime a b ha hb hab _ _ =>
    rw [← hd, (hA.mul hB).2 hab, TrivSqZeroExt.snd_mul, hc, hc,
      one_apply_ne ha.ne', one_apply_ne hb.ne']
    simp

theorem logDerivativeCoeffs_support (W : WeierstrassCurve K) (n : ℕ) (hn : ¬IsPrimePow n) :
    logDerivativeCoeffs W n = 0 := by
  have hp (v : HeightOneSpectrum (𝓞 K)) : IsPrimePow v.asIdeal.absNorm := by
    let : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
      @Fintype.ofFinite _ (Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv)
    rw [← BSDResearch.local_card_eq_norm v, Nat.card_eq_fintype_card]
    exact FiniteField.isPrimePow_card _
  apply convolution_log_support (W.LFunction : ArithmeticFunction ℂ) (inverseCoeffs W : ArithmeticFunction ℂ)
    _ _ _ n hn
  · apply IsMultiplicative.intCast
    apply isMultiplicative_eulerProduct
    intro v
    apply isMultiplicative_ofPowerSeries_of_isPrimePow
    · simpa [BSDResearch.local_card_eq_norm] using hp v
    · simp [localPowerSeries]
  · apply IsMultiplicative.intCast
    apply isMultiplicative_eulerProduct
    intro v
    exact isMultiplicative_ofPowerSeries_of_isPrimePow _ (hp v) _ (denominator_constant _)
  · rw [← intCoe_mul, mul_inverseCoeffs, intCoe_one]


/-- One may specify the continuation of the prime-power series independently
of the chosen meromorphic continuation of the original L-series. -/
theorem weakBSD_iff_primePower_limit (E : WeierstrassCurve.Affine ℚ) {L B : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation E L) (hB : Meromorphic B)
    (hagree : ∀ s : ℂ, 3/2 < s.re → B s = LSeries (logDerivativeCoeffs E) s) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      Tendsto (fun s ↦ (1-s) * B s) (𝓝[≠] 1) (𝓝 (Module.finrank ℤ E.Point : ℂ)) := by
  have hright {s : ℂ} (hs : 3/2 < s.re) : B s = -logDeriv L s := by
    have hl : L =ᶠ[𝓝 s] E.LSeries :=
      Filter.eventually_of_mem ((Complex.isOpen_re_gt (3/2)).mem_nhds hs) fun z hz ↦ hL.2 z hz
    rw [hagree s hs, (logDerivative_series E hs).2, (logDeriv_congr_nhds hl).eq_of_nhds]
  have hzero : meromorphicOrderAt (B + logDeriv L) 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.2
    filter_upwards [nhdsWithin_le_nhds ((Complex.isOpen_re_gt (3/2)).mem_nhds
      (show 3/2 < (2 : ℂ).re by norm_num))] with s hs
    simp [hright hs]
  have hone : meromorphicOrderAt (B + logDeriv L) 1 = ⊤ := by
    by_contra hf
    exact (hB.add hL.1.logDeriv).exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨1, hf⟩ 2 hzero
  have he : (fun s : ℂ ↦ (1-s)*B s) =ᶠ[𝓝[≠] 1] fun s ↦ (s-1)*logDeriv L s := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 hone] with s hs
    change B s + logDeriv L s = 0 at hs
    rw [eq_neg_of_add_eq_zero_left hs]
    ring
  exact (weakBSD_iff_logDeriv_limit E hL).trans (tendsto_congr' he).symm

end BSDEulerInverse

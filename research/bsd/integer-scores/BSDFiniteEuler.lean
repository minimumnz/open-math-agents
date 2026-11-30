import BSDEulerInverse

/-! Removing finitely many Euler factors of an elliptic curve preserves
the central order and allows transfer between curves over a number field. -/

open Filter ArithmeticFunction WeierstrassCurve NumberField IsDedekindDomain
open scoped ComplexConjugate

namespace BSDFiniteEuler

variable {K : Type*} [Field K] [NumberField K]

abbrev Place (K : Type*) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

noncomputable def localPoly (E : WeierstrassCurve K) (v : Place K) : Polynomial ℤ :=
  (E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)

private noncomputable def numerator (q : ℕ) (P : Polynomial ℤ) : ArithmeticFunction ℤ :=
  ofPowerSeries q (P : PowerSeries ℤ)

noncomputable def denominator (E : WeierstrassCurve K) (S : Finset (Place K)) :
    ArithmeticFunction ℤ := ∏ v ∈ S, numerator v.asIdeal.absNorm (localPoly E v)

noncomputable def multiplier (E : WeierstrassCurve K) (S : Finset (Place K)) (s : ℂ) : ℂ :=
  ∏ v ∈ S, (localPoly E v).eval₂ (Int.castRingHom ℂ) ((v.asIdeal.absNorm:ℂ)^(-s))

private theorem card_gt_one (v : Place K) : 1 < v.asIdeal.absNorm := by
  have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  rw [← BSDResearch.local_card_eq_norm v]; exact Finite.one_lt_card

private theorem coefficient_identity (E F : WeierstrassCurve K) (S : Finset (Place K))
    (h : ∀ v ∉ S, localPoly E v=localPoly F v) :
    E.LFunction * denominator E S = F.LFunction * denominator F S := by
  classical
  let q (v : Place K) := v.asIdeal.absNorm
  let G (W : WeierstrassCurve K) (v : Place K) :=
    (W.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let A (W : WeierstrassCurve K) (v : Place K) := ofPowerSeries (q v) (G W v)
  have hn : Northcott q := by simpa only [q,BSDResearch.local_card_eq_norm] using
      (BSDResearch.local_card_northcott (K:=K))
  have he (W : WeierstrassCurve K) : W.LFunction=eulerProduct (A W) := by
    unfold LFunction A q G localEulerFactor; simp only [BSDResearch.local_card_eq_norm]
  have ht (W : WeierstrassCurve K) (T : Finset (Place K)) (hs : S ⊆ T) :
      (∏ v ∈ T,A W v)*denominator W S = ∏ v ∈ T \ S,A W v := by
    rw [← Finset.prod_sdiff hs,mul_assoc,denominator,← Finset.prod_mul_distrib]
    have hh (v : Place K) : A W v * numerator (q v) (localPoly W v)=1 := by
      unfold A numerator; rw [← map_mul]
      have h0 : PowerSeries.constantCoeff (localPoly W v : PowerSeries ℤ)=1 := by
        unfold localPoly localPolynomial; split_ifs <;> simp
      rw [show G W v = PowerSeries.invOfUnit (localPoly W v) 1 by rfl,
        PowerSeries.invOfUnit_mul _ 1 h0,map_one]
    rw [Finset.prod_eq_one (fun v _ ↦ hh v),mul_one]
  have st (W : WeierstrassCurve K) (m : ℕ) :
      ∀ᶠ T : Finset (Place K) in atTop, (∏ v ∈ T, A W v) m = W.LFunction m := by
    rw [he]; exact tendsTo_eulerProduct_ofPowerSeries q (G W) (fun v ↦ by simp [G,localPowerSeries]) m
  ext n
  have hev := (eventually_all_finset n.divisorsAntidiagonal).2
    (fun ij _ ↦ (st E ij.1).and (st F ij.1))
  obtain ⟨T,hST,hT⟩ := ((eventually_ge_atTop S).and hev).exists
  have H : (∏ v ∈ T,A E v)*denominator E S=(∏ v ∈ T,A F v)*denominator F S := by
    rw [ht E T hST,ht F T hST]
    apply Finset.prod_congr rfl
    intro v hv
    have hp := h v (Finset.mem_sdiff.mp hv).2
    exact congrArg (ofPowerSeries (q v)) (congrArg (fun P : Polynomial ℤ ↦ PowerSeries.invOfUnit (P:PowerSeries ℤ) 1) hp)
  have Hn := congrArg (fun f : ArithmeticFunction ℤ ↦ f n) H
  simp only [mul_apply] at Hn ⊢
  convert Hn using 1 <;> apply Finset.sum_congr rfl <;> intro ij hij <;>
    first | rw [(hT ij hij).1] | rw [(hT ij hij).2]

private theorem polynomial_hasSum (P : Polynomial ℤ) {q : ℕ} (hq : 1<q) (s : ℂ) :
    HasSum (LSeries.term ((↑) ∘ numerator q P) s)
      (P.eval₂ (Int.castRingHom ℂ) ((q:ℂ)^(-s))) := by
  classical
  let A := P.support.image (fun k ↦ q^k)
  let f := LSeries.term ((Int.cast (R:=ℂ)) ∘ numerator q P) s
  have h : HasSum f (∑ n ∈ A, f n) := by
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      have h0 : numerator q P n=0 := by
        by_cases he : ∃ k, q^k=n
        · obtain ⟨k,rfl⟩ := he
          have hk : k ∉ P.support := fun hm ↦ hn (Finset.mem_image.mpr ⟨_,hm,rfl⟩)
          simp [numerator,ofPowerSeries_apply_pow hq,Polynomial.coeff_coe,not_ne_iff.mp (mt Polynomial.mem_support_iff.mpr hk)]
        · rw [numerator, ofPowerSeries_apply hq,Function.extend_apply' _ _ _ he]; rfl
      simp [f,LSeries.term,h0]
  have he : (∑ n ∈ A,f n)=P.eval₂ (Int.castRingHom ℂ) ((q:ℂ)^(-s)) := by
    dsimp only [f,A]
    rw [Finset.sum_image (Nat.pow_right_injective hq).injOn,Polynomial.eval₂_eq_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [LSeries.term_of_ne_zero (pow_ne_zero k (by omega))]
    simp only [Function.comp_apply,numerator,ofPowerSeries_apply_pow hq,Polynomial.coeff_coe,Int.coe_castRingHom,Nat.cast_pow]
    rw [← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul,Complex.cpow_neg,inv_pow,div_eq_mul_inv]
  exact he ▸ h

private theorem eval_product (E : WeierstrassCurve K) (S : Finset (Place K)) (s : ℂ) :
    LSeriesSummable ((↑) ∘ denominator E S) s ∧
    LSeries ((↑) ∘ denominator E S) s = multiplier E S s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [denominator,multiplier,Finset.prod_empty]
    constructor
    · have h := (polynomial_hasSum (1:Polynomial ℤ) (q:=2) (by decide) s).summable
      change Summable (LSeries.term (Int.cast ∘ ⇑(1:ArithmeticFunction ℤ)) s)
      simpa only [numerator,Polynomial.coe_one,map_one] using h
    · change LSeries (↑(1 : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) s=1
      rw [intCoe_one]; change LSeries (fun n ↦ (1 : ArithmeticFunction ℂ) n) s=1
      rw [one_eq_delta,LSeries_delta]; rfl
  | @insert v S hv ih =>
    have hn := polynomial_hasSum (localPoly E v) (card_gt_one v) s
    let a := numerator v.asIdeal.absNorm (localPoly E v)
    have hsum : LSeriesSummable (a : ArithmeticFunction ℂ) s := hn.summable
    have he : denominator E (insert v S)=a*denominator E S := Finset.prod_insert hv
    change LSeriesSummable (↑(denominator E (insert v S)) : ArithmeticFunction ℂ) s ∧
      LSeries (↑(denominator E (insert v S)) : ArithmeticFunction ℂ) s=_
    rw [he,intCoe_mul]
    refine ⟨ArithmeticFunction.LSeriesSummable_mul (f:=(a:ArithmeticFunction ℂ)) (g:=(denominator E S:ArithmeticFunction ℂ)) hsum ih.1,?_⟩
    have hprod := ArithmeticFunction.LSeries_mul' (f:=(a:ArithmeticFunction ℂ)) (g:=(denominator E S:ArithmeticFunction ℂ)) hsum ih.1
    refine hprod.trans ?_
    change LSeries ((↑) ∘ a) s * LSeries ((↑) ∘ denominator E S) s = _
    rw [show LSeries ((↑) ∘ a) s = _ from hn.tsum_eq,ih.2]
    simp only [multiplier,Finset.prod_insert hv]


private theorem linear_ne_zero {a z : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hz : r*‖z‖ < 1) :
    1-a*z ≠ 0 := by
  intro he
  have hh : a*z=1 := (sub_eq_zero.mp he).symm
  have hnorm := calc
    ‖a*z‖ = ‖a‖*‖z‖ := norm_mul _ _
    _ ≤ r*‖z‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    _ < 1 := hz
  simp [hh] at hnorm

private theorem quadratic_ne_zero (a : ℤ) (q : ℕ) (ha : a^2 ≤ 4*(q:ℤ)) (z : ℂ)
    (hz : Real.sqrt q*‖z‖<1) : 1-(a:ℂ)*z+(q:ℂ)*z^2≠0 := by
  have h : (a:ℝ)^2 ≤ 4*(q:ℝ) := by exact_mod_cast ha
  let α : ℂ := ⟨a/2, Real.sqrt (q-(a/2:ℝ)^2)⟩
  have hns : Complex.normSq α=q := by
    simp only [Complex.normSq_apply,α,← sq]
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  have hnorm : ‖α‖=Real.sqrt q := by rw [Complex.norm_def,hns]
  have hprod : α*conj α=(q:ℂ) := by simp [Complex.mul_conj,hns]
  have hsum : α+conj α=(a:ℂ) := by
    rw [Complex.add_conj]; dsimp [α]; push_cast; ring
  rw [← hsum,← hprod,show 1-(α+conj α)*z+α*conj α*z^2=(1-α*z)*(1-conj α*z) by ring]
  exact mul_ne_zero (linear_ne_zero hnorm.le hz) (linear_ne_zero (by rw [Complex.norm_conj]; exact hnorm.le) hz)

theorem local_ne_zero (E : WeierstrassCurve K) (v : Place K) (s : ℂ) (hs : 1/2<s.re) :
    (localPoly E v).eval₂ (Int.castRingHom ℂ) ((v.asIdeal.absNorm:ℂ)^(-s)) ≠ 0 := by
  classical
  let q := v.asIdeal.absNorm
  let V := E.baseChange (v.adicCompletion K)
  let R := v.adicCompletionIntegers K
  let k := IsLocalRing.ResidueField R
  let W := (V.minimal R).reduction R
  let z := (q:ℂ)^(-s)
  have hq : 1<(q:ℝ) := by exact_mod_cast card_gt_one v
  have hpos : 0<(q:ℝ) := by linarith
  have hz : Real.sqrt q*‖z‖<1 := by
    rw [show ‖z‖=(q:ℝ)^(-s.re) by simpa [z] using Complex.norm_natCast_cpow_of_pos (by dsimp [q]; have := card_gt_one v; omega) (-s),
      Real.sqrt_eq_rpow,← Real.rpow_add hpos]
    exact (Real.rpow_lt_rpow_of_exponent_lt hq (show 1/2 + -s.re < 0 by linarith)).trans_eq (Real.rpow_zero _)
  have h1 : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq.le
  have hcard : Nat.card k=q := BSDResearch.local_card_eq_norm v
  by_cases hg : (V.minimal R).HasGoodReduction R
  · let a : ℤ := q+1-(Nat.card W.toAffine.Point:ℤ)
    have hpoly : localPoly E v = 1-Polynomial.C a*Polynomial.X+Polynomial.C (q:ℤ)*Polynomial.X^2 := by
      unfold localPoly localPolynomial
      rw [if_pos hg,hcard]
    have : Fintype k := @Fintype.ofFinite _ (Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K:=K)).toEquiv)
    have : W.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    have ha : a^2 ≤ 4*(q:ℤ) := by
      simpa [a,← hcard] using MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound W
    rw [hpoly]; simpa only [Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_X,Polynomial.eval₂_C,Polynomial.eval₂_one,Polynomial.eval₂_pow,Int.coe_castRingHom,Int.cast_natCast] using quadratic_ne_zero a q ha z hz
  · change (V.localPolynomial R).eval₂ _ z ≠ 0
    unfold localPolynomial
    rw [if_neg hg]
    split_ifs
    · simpa using linear_ne_zero (a:=(1:ℂ)) (by simpa using h1) hz
    · simpa using linear_ne_zero (a:=(-1:ℂ)) (by simpa using h1) hz
    · simp

theorem multiplier_ne_zero (E : WeierstrassCurve K) (S : Finset (Place K)) (s : ℂ)
    (hs : 1/2<s.re) : multiplier E S s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ ↦ local_ne_zero E v s hs

theorem multiplier_differentiable (E : WeierstrassCurve K) (S : Finset (Place K)) :
    Differentiable ℂ (multiplier E S) := by
  apply Differentiable.fun_finsetProd
  intro v _
  simp_rw [Polynomial.eval₂_eq_eval_map]
  exact (Polynomial.differentiable _).comp <|
    differentiable_id.neg.const_cpow (c:=(v.asIdeal.absNorm:ℂ)) (Or.inl (by exact_mod_cast (show v.asIdeal.absNorm ≠ 0 by have := card_gt_one v; omega)))

theorem LSeries_denominator (W : WeierstrassCurve K) (S : Finset (Place K))
    {s : ℂ} (hs : 3/2<s.re) : W.LSeries s*multiplier W S s =
      LSeries (↑(W.LFunction*denominator W S) : ArithmeticFunction ℂ) s := by
  rw [intCoe_mul]
  apply Eq.trans _ (ArithmeticFunction.LSeries_mul' (f:=(W.LFunction:ArithmeticFunction ℂ))
    (g:=(denominator W S:ArithmeticFunction ℂ)) (BSDResearch.LSeriesSummable_of_three_halves_lt_re W hs)
    (eval_product W S s).1).symm
  exact congrArg (W.LSeries s * ·) (eval_product W S s).2.symm

theorem LSeries_mul_multiplier (E F : WeierstrassCurve K) (S : Finset (Place K))
    (h : ∀ v ∉ S, localPoly E v=localPoly F v) {s : ℂ} (hs : 3/2<s.re) :
    E.LSeries s*multiplier E S s=F.LSeries s*multiplier F S s := by
  rw [LSeries_denominator E S hs,LSeries_denominator F S hs,coefficient_identity E F S h]

/-- Central orders transfer on deleting any finite set of local factors.
The same explicit ratio transfers the meromorphic continuation. -/
theorem transfer (E F : WeierstrassCurve K) (S : Finset (Place K))
    (h : ∀ v ∉ S, localPoly E v=localPoly F v) {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation E L) :
    ∃ M : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation F M ∧
      ∀ z : ℂ, 1/2<z.re → meromorphicOrderAt M z=meromorphicOrderAt L z := by
  let D := multiplier E S / multiplier F S
  have hd (W : WeierstrassCurve K) (z : ℂ) := (multiplier_differentiable W S).analyticAt z
  have hm (z : ℂ) : MeromorphicAt D z := (hd E z).meromorphicAt.div (hd F z).meromorphicAt
  refine ⟨L*D,⟨fun z ↦ (hL.1 z).mul (hm z),?_⟩,?_⟩
  · intro s hs
    change L s * (multiplier E S s / multiplier F S s) = F.LSeries s
    rw [hL.2 s hs,← mul_div_assoc]
    exact (div_eq_iff (multiplier_ne_zero F S s (by linarith))).mpr (LSeries_mul_multiplier E F S h hs)
  · intro z hz
    have hDz : AnalyticAt ℂ D z := (hd E z).div (hd F z) (multiplier_ne_zero F S z hz)
    have hnz : D z≠0 := div_ne_zero (multiplier_ne_zero E S z hz) (multiplier_ne_zero F S z hz)
    rw [meromorphicOrderAt_mul (hL.1 z) (hm z),hDz.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hnz,add_zero]

theorem weakBSD_iff_of_cofinite_localPoly [DecidableEq K] (E F : WeierstrassCurve.Affine K)
    (h : ∀ᶠ v in cofinite, localPoly E v=localPoly F v)
    (hr : Module.finrank ℤ E.Point=Module.finrank ℤ F.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔ WeierstrassCurve.Affine.NumberField.WeakBSD F := by
  classical
  have hfin : {v | ¬ localPoly E v = localPoly F v}.Finite := h
  let S := hfin.toFinset
  have he (v : Place K) (hv : v∉S) : localPoly E v=localPoly F v := by simpa [S] using hv
  constructor
  · rintro ⟨L,hL,ho⟩
    obtain ⟨M,hM,hm⟩ := transfer E F S he hL
    exact ⟨M,hM,by rw [hm 1 (by norm_num),ho,hr]⟩
  · rintro ⟨L,hL,ho⟩
    obtain ⟨M,hM,hm⟩ := transfer F E S (fun v hv ↦ (he v hv).symm) hL
    exact ⟨M,hM,by rw [hm 1 (by norm_num),ho,hr]⟩

end BSDFiniteEuler

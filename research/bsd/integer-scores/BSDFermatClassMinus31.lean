import BSDFermatClassRank
import BSDMordellDescentClasses

/-! The three-class upper bound is attained on the Fermat twist by −31 and its isogenous partner. -/
namespace BSDFermatClassMinus31
open QuadraticNumberFields BSDMordellHalfOrder BSDFermatKummerImage BSDFermatTwistRankBound BSDMordellScaling
open scoped NumberField nonZeroDivisors
private instance sf : Fact (Squarefree (D 23)) := by
  constructor; apply Int.squarefree_natAbs.mp
  change Squarefree (3*31:ℕ)
  exact (Nat.squarefree_mul (by decide)).mpr ⟨Nat.prime_three.squarefree,(by decide : Nat.Prime 31).squarefree⟩
private instance neone : Fact (D 23≠1) := ⟨by decide⟩
private instance sfNeg : Fact (Squarefree (D (-8))) := by
  constructor; apply Int.squarefree_natAbs.mp; exact (by decide : Nat.Prime 31).squarefree
private instance neNeg : Fact (D (-8)≠1) := ⟨by decide⟩
private abbrev R := S 23

private theorem norm_pair (a b : ℤ) :
    (Ideal.span {(a:R)+b*w 23}).absNorm=(a^2+a*b-23*b^2).natAbs := by
  rw [Ideal.absNorm_span_singleton]
  congr 1
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int (K:=K 23),Qsqrtd.algebraNorm_ratAlgebra_eq_qsqrtdNorm]
  have h := @QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zOnePlusSqrtOverTwo_of_eq_apply 23 sf neone (show R from (a:R)+(b:R)*w 23)
  change ZOnePlusSqrtdOverTwo.toQsqrtdHom 23 (basisEquiv 23 ((a:R)+b*w 23))=_ at h
  refine (congrArg Qsqrtd.norm h.symm).trans ?_
  rw [QuadraticNumberFields.RingOfIntegers.norm_zOnePlusSqrtOverTwo_toQsqrtd]
  simp only [map_add,map_mul,map_intCast,basis_w]
  simp [QuadraticAlgebra.norm_def]
  <;> ring

private theorem bound : Qsqrtd.minkowskiBound (D 23) < 5 := by
  rw [Qsqrtd.minkowskiBound,Qsqrtd.nrComplexPlaces_eq_zero_of_pos _ (by decide),
    QuadraticNumberFields.RingOfIntegers.discr_of_mod_four_eq_one _ (by decide)]
  norm_num [D]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤93)]

private theorem inert {P : Ideal R} (hP : P.absNorm=2) : False := by
  letI : Finite (R ⧸ P) := (Ideal.absNorm_ne_zero_iff _).mp (by omega)
  letI : Fintype (R ⧸ P) := Fintype.ofFinite _
  have hc : Fintype.card (R ⧸ P)=2 := by rw [←Nat.card_eq_fintype_card]; exact hP
  let f := (ZMod.ringEquivOfPrime (R ⧸ P) Nat.prime_two hc).symm.toRingHom.comp (Ideal.Quotient.mk P)
  have H : (f (w 23))^2=f (w 23)+23 := by simpa only [map_pow,map_add,map_intCast,Int.cast_ofNat,map_ofNat] using congrArg f (w_sq 23)
  exact (by decide : ∀ x : ZMod 2, x^2 ≠x+23) _ H

private theorem norm_three {P : Ideal R} (hp : P.IsPrime) (hn : P.absNorm=3) : P.IsPrincipal := by
  have hm : (3:R)∈P := by simpa [hn] using Ideal.absNorm_mem P
  have prod : (4+w 23)*(5-w 23) = (-3:R) := by linear_combination -(w_sq 23)
  have H := hp.mem_or_mem (prod.symm ▸ P.neg_mem hm)
  have principal (v : R) (hv : v∈P) (hN : (Ideal.span {v}).absNorm=3) : P.IsPrincipal := by
    let I := Ideal.span {v}
    have hI : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [show Ideal.absNorm I=3 from hN]; exact (Nat.prime_iff.mp (by decide : Nat.Prime 3)).irreducible)
    have h0 : I≠⊥ := by intro HH; change Ideal.absNorm I=3 at hN; rw [HH] at hN; simpa using hN
    have he := (hI.isMaximal h0).eq_of_le hp.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr hv)
    exact ⟨v,he.symm⟩
  rcases H with h|h
  · apply principal _ h; simpa using norm_pair 4 1
  · apply principal _ h; simpa [sub_eq_add_neg] using norm_pair 5 (-1)

private theorem norm_four {P : Ideal R} (hp : P.IsPrime) (h : P.absNorm=4) : P.IsPrincipal := by
  have hm : (2:R)^2 ∈ P := by norm_num; simpa [h] using Ideal.absNorm_mem P
  have div : P∣Ideal.span {(2:R)} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr (hp.mem_of_pow_mem 2 hm))
  obtain ⟨J,hJ⟩ := div
  have hn : (Ideal.span {(2:R)}).absNorm=4 := by simpa using norm_pair 2 0
  rw [hJ,map_mul,h] at hn
  have ht := Ideal.absNorm_eq_one_iff.mp (show J.absNorm=1 by omega)
  rw [ht,Ideal.mul_top] at hJ
  exact ⟨2,hJ.symm⟩

theorem real_class_number : NumberField.classNumber (K 23)=1 := by
  apply Qsqrtd.classNumber_eq_one_of_forall_le_minkowskiBound_isPrincipal
  intro P hp h0 hb
  have hn : P.absNorm≠0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨P,mem_nonZeroDivisors_iff_ne_zero.mpr h0⟩
  have h1 : P.absNorm≠1 := fun h ↦ hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h4 : P.absNorm<5 := by exact_mod_cast hb.trans_lt bound
  by_cases h2 : P.absNorm=2
  · exact (inert h2).elim
  · by_cases h3 : P.absNorm=3
    · exact norm_three hp h3
    · exact norm_four hp (by omega)


theorem imaginary_class_number : NumberField.classNumber (K (-8))=3 := by
  rw [classNumber_qsqrtd_eq_reducedForms_card _ (by decide),
    BinaryQuadraticForm.enumPrimitiveReducedForms_card_eq_length]
  decide +kernel

theorem rank_two : Module.finrank ℤ (curve (-476656:ℚ)).toAffine.Point=2 := by
  have : Fact (Squarefree (D (partner (-8)))) := sf
  have : Fact (D (partner (-8))≠1) := neone
  have e : b (-8)=(-476656:ℚ) := by norm_num [b,D]
  have hi := BSDFermatClassRank.class_number_bound (-8)
  have hr : NumberField.classNumber (K (partner (-8)))=1 := real_class_number
  rw [e,imaginary_class_number,hr] at hi
  have h2 : Module.finrank ℤ (curve (-476656:ℚ)).toAffine.Point≤2 := by
    simpa [Nat.prime_three.factorization] using hi
  apply h2.antisymm
  have hb : ¬IsSquare (-476656:ℚ) := e ▸ nonsquare (-8)
  have he : b 23=(-27*(-476656):ℚ) := by norm_num [b,D]
  have hB : ¬IsSquare (-27*(-476656):ℚ) := he ▸ nonsquare 23
  exact BSDMordellRankWitness.integral_rank_two (x:=80) (y:=188) (X:=-212) (Y:=1828)
    (b:=-476656) (p:=7) (q:=5) hb hB (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem partner_rank_two : Module.finrank ℤ (curve (12869712:ℚ)).toAffine.Point=2 := by
  have h := BSDMordellThreeIsogeny.rank_eq (-476656:ℚ) (by norm_num)
  rw [rank_two] at h
  rw [show -27*(-476656:ℚ)=12869712 by norm_num] at h
  exact h.symm

end BSDFermatClassMinus31

import BSDFermatSmallNormIdeals

/-! Rational rank two for the quadratic twists of the Fermat cubic by 85 and 109. -/
namespace BSDFermatPairRanks
open QuadraticNumberFields BSDMordellHalfOrder BSDFermatKummerImage BSDFermatTwistRankBound BSDMordellScaling
open BSDFermatSmallNormIdeals BSDCubicIdealClasses
open scoped NumberField nonZeroDivisors

private instance sf85 : Fact (Squarefree (D 21)) := ⟨Int.squarefree_natAbs.mp
  ((Nat.squarefree_iff_nodup_primeFactorsList (by decide)).mpr (by decide +kernel))⟩
private instance sf255 : Fact (Squarefree (D (-64))) := ⟨Int.squarefree_natAbs.mp
  ((Nat.squarefree_iff_nodup_primeFactorsList (by decide)).mpr (by decide +kernel))⟩
private instance sf109 : Fact (Squarefree (D 27)) := ⟨Int.squarefree_natAbs.mp
  ((Nat.squarefree_iff_nodup_primeFactorsList (by decide)).mpr (by decide +kernel))⟩
private instance sf327 : Fact (Squarefree (D (-82))) := ⟨Int.squarefree_natAbs.mp
  ((Nat.squarefree_iff_nodup_primeFactorsList (by decide)).mpr (by decide +kernel))⟩
private instance n85 : Fact (D 21≠1) := ⟨by decide⟩
private instance n255 : Fact (D (-64)≠1) := ⟨by decide⟩
private instance n109 : Fact (D 27≠1) := ⟨by decide⟩
private instance n327 : Fact (D (-82)≠1) := ⟨by decide⟩

private theorem mk_bound (k n : ℤ) [Fact (Squarefree (D k))] [Fact (D k≠1)] (hk : 0<D k) (hn : 0<n)
    (hb : D k<(2*n)^2) : Qsqrtd.minkowskiBound (D k)<n := by
  rw [Qsqrtd.minkowskiBound,Qsqrtd.nrComplexPlaces_eq_zero_of_pos _ hk,
    QuadraticNumberFields.RingOfIntegers.discr_of_mod_four_eq_one _ (by unfold D; omega)]
  have hk' : 0<((D k:ℤ):ℝ) := by exact_mod_cast hk
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hb' : ((D k:ℤ):ℝ)<(2*(n:ℝ))^2 := by exact_mod_cast hb
  norm_num [abs_of_pos hk']
  nlinarith [(Real.sqrt_lt' (by positivity : 0<2*(n:ℝ))).mpr hb']

/-- The square of every ideal class in the real quadratic field of discriminant 85 is trivial. -/
theorem class85_exp (C : ClassGroup (S 21)) : C^2=1 := by
  let H := (powMonoidHom (α:=ClassGroup (S 21)) 2).ker
  change C∈H
  apply (Subgroup.mem_closure.mp (Qsqrtd.classGroup_mem_closure_prime_ideals_le_minkowskiBound (D 21) C)) H
  rintro _ ⟨P,hprime,hbound,rfl⟩
  have hp0 : (P:Ideal (S 21))≠⊥ := nonZeroDivisors.coe_ne_zero P
  have hN := Ideal.absNorm_ne_zero_of_nonZeroDivisors P
  have hn1 : (P:Ideal (S 21)).absNorm≠1 := fun e ↦ hprime.ne_top (Ideal.absNorm_eq_one_iff.mp e)
  have hn5 : (P:Ideal (S 21)).absNorm<5 := by
    exact_mod_cast hbound.trans_lt (mk_bound 21 5 (by decide) (by decide) (by decide))
  have hn2 : (P:Ideal (S 21)).absNorm≠2 := inert_two 21 (by decide)
  change (ClassGroup.mk0 P)^2=1
  rw [←map_pow,ClassGroup.mk0_eq_one_iff]
  change ((P:Ideal (S 21))^2).IsPrincipal
  rcases (show (P:Ideal (S 21)).absNorm=3 ∨ (P:Ideal (S 21)).absNorm=4 by omega) with h|h
  · exact prime_power 21 hprime (by decide) h 3 1 (-2) 1 (by decide) (by decide)
  · obtain ⟨u,hu⟩ := norm_four 21 hprime h
    exact ⟨u^2,by rw [hu,Ideal.span_singleton_pow]⟩

theorem real85_torsion : Nat.card (Torsion (S 21))=1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun x y ↦ ?_⟩,⟨1⟩⟩
  have H (z : Torsion (S 21)) : z.val=1 := by
    have h := z.prop
    change z.val^3=1 at h
    rwa [pow_succ,class85_exp,one_mul] at h
  exact Subtype.ext ((H x).trans (H y).symm)

theorem real109_class_number : NumberField.classNumber (K 27)=1 := by
  apply Qsqrtd.classNumber_eq_one_of_forall_le_minkowskiBound_isPrincipal
  intro P hp h0 hbound
  have hn0 : P.absNorm≠0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (show (Ideal (S 27))⁰ from ⟨P,mem_nonZeroDivisors_iff_ne_zero.mpr h0⟩)
  have hn1 : P.absNorm≠1 := fun he ↦ hp.ne_top (Ideal.absNorm_eq_one_iff.mp he)
  have hn2 : P.absNorm≠2 := inert_two 27 (by decide)
  have hn6 : P.absNorm<6 := by exact_mod_cast hbound.trans_lt (mk_bound 27 6 (by decide) (by decide) (by decide))
  rcases (show P.absNorm=3 ∨ P.absNorm=4 ∨ P.absNorm=5 by omega) with h|h|h
  · simpa using prime_power 27 (e:=1) hp (by decide) h 5 1 4 (-1) (by decide) (by decide)
  · exact norm_four 27 hp h
  · simpa using prime_power 27 (e:=1) hp (by decide) h 14 3 (-6) 1 (by decide) (by decide)

theorem imaginary255_class_number : NumberField.classNumber (K (-64))=12 := by
  rw [classNumber_qsqrtd_eq_reducedForms_card _ (by decide),BinaryQuadraticForm.enumPrimitiveReducedForms_card_eq_length]
  decide +kernel

theorem imaginary327_class_number : NumberField.classNumber (K (-82))=12 := by
  rw [classNumber_qsqrtd_eq_reducedForms_card _ (by decide),BinaryQuadraticForm.enumPrimitiveReducedForms_card_eq_length]
  decide +kernel

private theorem rank_bound (k : ℤ) [Fact (Squarefree (D k))] [Fact (D k≠1)]
    [Fact (Squarefree (D (partner k)))] [Fact (D (partner k)≠1)]
    (hr : Nat.card (Torsion (S k))=1) (hi : NumberField.classNumber (K (partner k))=12) :
    Module.finrank ℤ (curve (b k)).toAffine.Point≤2 := by
  have h := BSDFermatClassRank.rank_dvd k
  have hcl : Nat.card (Torsion (S (partner k))) ∣ NumberField.classNumber (K (partner k)) := by
    simpa only [NumberField.classNumber,Nat.card_eq_fintype_card] using (Torsion (S (partner k))).card_subgroup_dvd_card
  rw [hr,mul_one] at h
  rw [hi] at hcl
  have h36 := h.trans (Nat.mul_dvd_mul_left 3 hcl)
  by_contra! hl
  have hd := (pow_dvd_pow 3 hl).trans h36
  exact (by decide : ¬ 3^3∣3*12) hd

theorem rank85 : Module.finrank ℤ (curve (9826000:ℚ)).toAffine.Point=2 := by
  have : Fact (Squarefree (D (partner 21))) := sf255
  have : Fact (D (partner 21)≠1) := n255
  have e : b 21=(9826000:ℚ) := by norm_num [b,D]
  have h := rank_bound 21 real85_torsion imaginary255_class_number
  rw [e] at h
  apply h.antisymm
  have he : b (-64)=(-27*9826000:ℚ) := by norm_num [b,D]
  have hb : ¬IsSquare (9826000:ℚ) := e ▸ nonsquare 21
  have hB : ¬IsSquare (-27*9826000:ℚ) := he ▸ nonsquare (-64)
  exact BSDMordellRankWitness.integral_rank_two (b:=9826000) (x:=-204) (y:=1156) (X:=705) (Y:=9225)
    (p:=7) (q:=7) hb hB (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem rank109 : Module.finrank ℤ (curve (20720464:ℚ)).toAffine.Point=2 := by
  have : Fact (Squarefree (D (partner 27))) := sf327
  have : Fact (D (partner 27)≠1) := n327
  have e : b 27=(20720464:ℚ) := by norm_num [b,D]
  have hc : Nat.card (Torsion (S 27))∣NumberField.classNumber (K 27) := by
    simpa only [NumberField.classNumber,Nat.card_eq_fintype_card] using (Torsion (S 27)).card_subgroup_dvd_card
  rw [real109_class_number,Nat.dvd_one] at hc
  have h := rank_bound 27 hc imaginary327_class_number
  rw [e] at h
  apply h.antisymm
  have he : b (-82)=(-27*20720464:ℚ) := by norm_num [b,D]
  have hb : ¬IsSquare (20720464:ℚ) := e ▸ nonsquare 27
  have hB : ¬IsSquare (-27*20720464:ℚ) := he ▸ nonsquare (-82)
  exact BSDMordellRankWitness.integral_rank_two (b:=20720464) (x:=300) (y:=6908) (X:=2289) (Y:=106929)
    (p:=7) (q:=5) hb hB (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

end BSDFermatPairRanks

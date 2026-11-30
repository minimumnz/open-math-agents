import BSDFermatTwistCriterion
import BSDMordellDescentClasses

/-! The three-descent images of the quadratic twist of the Fermat cubic by five. -/
namespace BSDFermatTwistRanks
open QuadraticNumberFields BSDMordellHalfOrder BSDFermatKummerImage BSDMordellScaling
open scoped NumberField nonZeroDivisors
noncomputable section

private instance sf5 : Fact (Squarefree (D 1)) := by
  constructor; apply Int.squarefree_natAbs.mp; exact (by norm_num : Nat.Prime 5).squarefree
private instance sf15 : Fact (Squarefree (D (-4))) := by
  constructor
  apply Int.squarefree_natAbs.mp
  change Squarefree (3*5:ℕ)
  exact (Nat.squarefree_mul (by decide)).mpr ⟨Nat.prime_three.squarefree,(by decide : Nat.Prime 5).squarefree⟩
private instance ne5 : Fact (D 1≠1) := ⟨by decide⟩
private instance ne15 : Fact (D (-4)≠1) := ⟨by decide⟩

theorem real_class_number : NumberField.classNumber (K 1)=1 := by
  have H : Qsqrtd.minkowskiBound (D 1)<2 := by
    rw [Qsqrtd.minkowskiBound,Qsqrtd.nrComplexPlaces_eq_zero_of_pos _ (by decide),
      QuadraticNumberFields.RingOfIntegers.discr_of_mod_four_eq_one _ (by decide)]
    norm_num [D]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  apply Qsqrtd.classNumber_eq_one_of_forall_le_minkowskiBound_isPrincipal
  intro P hp h0 h
  have hn : P.absNorm≠0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨P,mem_nonZeroDivisors_iff_ne_zero.mpr h0⟩
  have h1 : P.absNorm≠1 := fun he ↦ hp.ne_top (Ideal.absNorm_eq_one_iff.mp he)
  have h2 : P.absNorm<2 := by exact_mod_cast h.trans_lt H
  omega

theorem imaginary_class_number : NumberField.classNumber (K (-4))=2 := by
  rw [classNumber_qsqrtd_eq_reducedForms_card _ (by decide),
    BinaryQuadraticForm.enumPrimitiveReducedForms_card_eq_length]
  decide +kernel

theorem rank_one : Module.finrank ℤ (curve (2000:ℚ)).toAffine.Point=1 := by
  have e5 : b 1=(2000:ℚ) := by norm_num [b,D]
  have : Fact (Squarefree (D (BSDFermatTwistRankBound.partner 1))) := sf15
  have : Fact (D (BSDFermatTwistRankBound.partner 1)≠1) := ne15
  have hr := BSDFermatTwistCriterion.rank_one_iff_point 1 (by decide)
    (by rw [real_class_number]; decide) (show Nat.Coprime 3 (NumberField.classNumber (K (-4))) by
      rw [imaginary_class_number]; decide)
  rw [e5] at hr
  refine hr.mpr ⟨20,100,by norm_num,?_⟩
  exact BSDMordellRankWitness.no_lift (x:=20) (y:=100) (b:=2000) (q:=17) (by norm_num) (by decide +kernel)

end
end BSDFermatTwistRanks

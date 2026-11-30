import BSDShortRankWitness
import BSDFermatPairRanks

/-! Rational rank one for the twists by 17 and −11, using modular
two-division obstructions and quadratic class-number bounds. -/
namespace BSDFermatOddRanks
open BSDFermatKummerImage BSDMordellScaling BSDMordellHalfOrder BSDFermatTwistRankBound BSDFermatSmallNormIdeals
open BSDRankZeroIsogenyClass BSDShortRankWitness BSDShortHalvingTest
open QuadraticNumberFields WeierstrassCurve WeierstrassCurve.Affine
open scoped NumberField nonZeroDivisors
noncomputable section
private instance s17 : Fact (Squarefree (D 4)) := ⟨Int.squarefree_natAbs.mp
  ((Nat.squarefree_iff_nodup_primeFactorsList (by decide)).mpr (by decide +kernel))⟩
private instance n17 : Fact (D 4≠1) := ⟨by decide⟩
private instance s51 : Fact (Squarefree (D (-13))) := ⟨Int.squarefree_natAbs.mp
  ((Nat.squarefree_iff_nodup_primeFactorsList (by decide)).mpr (by decide +kernel))⟩
private instance n51 : Fact (D (-13)≠1) := ⟨by decide⟩
private instance s11 : Fact (Squarefree (D (-3))) := ⟨Int.squarefree_natAbs.mp
  ((Nat.squarefree_iff_nodup_primeFactorsList (by decide)).mpr (by decide +kernel))⟩
private instance n11 : Fact (D (-3)≠1) := ⟨by decide⟩
private instance s33 : Fact (Squarefree (D 8)) := ⟨Int.squarefree_natAbs.mp
  ((Nat.squarefree_iff_nodup_primeFactorsList (by decide)).mpr (by decide +kernel))⟩
private instance n33 : Fact (D 8≠1) := ⟨by decide⟩

private theorem real_small (k v : ℤ) [Fact (Squarefree (D k))] [Fact (D k≠1)] (hk : 0<D k) (hsmall : D k<36)
    (hN : (v^2+v-k).natAbs=2) : NumberField.classNumber (K k)=1 := by
  apply Qsqrtd.classNumber_eq_one_of_forall_le_minkowskiBound_isPrincipal
  intro P hp h0 hbound
  have hn0 : P.absNorm≠0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (show (Ideal (S k))⁰ from ⟨P,mem_nonZeroDivisors_iff_ne_zero.mpr h0⟩)
  have hn1 : P.absNorm≠1 := fun he ↦ hp.ne_top (Ideal.absNorm_eq_one_iff.mp he)
  have hn3 : P.absNorm<3 := by exact_mod_cast hbound.trans_lt (BSDFermatPairRanks.mk_bound k 3 hk (by decide) hsmall)
  have h2 : P.absNorm=2 := by omega
  simpa using prime_power k (e:=1) hp (by decide) h2 v 1 (-v) 1 (by simpa using hN) (by push_cast; ring)

theorem class_numbers : NumberField.classNumber (K 4)=1 ∧ NumberField.classNumber (K (-13))=2 ∧
    NumberField.classNumber (K (-3))=1 ∧ NumberField.classNumber (K 8)=1 := by
  refine ⟨real_small 4 1 (by decide) (by decide) (by decide),?_,?_,real_small 8 2 (by decide) (by decide) (by decide)⟩ <;>
    rw [classNumber_qsqrtd_eq_reducedForms_card _ (by decide),BinaryQuadraticForm.enumPrimitiveReducedForms_card_eq_length] <;> decide +kernel

private theorem witness (B x y : ℤ) (hB : B≠0) (q : ℕ)
    (ht : ∀ t : ZMod 7, t^3+(B:ZMod 7)≠0) (h : y^2=x^3+B)
    (hmod : ∀ T : ZMod q, evaluate (coeffA 0 x y:ZMod q) (coeffX 0 x y:ZMod q) (coeffY 0 x y:ZMod q) T≠0) :
    0<Module.finrank ℤ (curve (B:ℚ)).toAffine.Point := by
  let : (short 0 (B:ℚ)).IsElliptic := elliptic (by exact_mod_cast hB)
  have he : (short 0 (B:ℚ)).Nonsingular (x:ℚ) y :=
    equation_iff_nonsingular.mp (BSDShortTwoDivision.equation.mpr (by exact_mod_cast (show y^2=x^3+0*x+B by simpa using h)))
  exact rank_pos (no_root_mod (a:=0) (b:=B) 7 (by simpa using ht)) he (obstruct he q hmod)

theorem rank17 : Module.finrank ℤ (curve (78608:ℚ)).toAffine.Point=1 := by
  have : Fact (Squarefree (D (partner 4))) := s51
  have : Fact (D (partner 4)≠1) := n51
  have hi := BSDFermatClassRank.class_number_bound 4
  change Module.finrank ℤ (curve (b 4)).toAffine.Point≤1+(NumberField.classNumber (K 4)).factorization 3+(NumberField.classNumber (K (-13))).factorization 3 at hi
  rw [class_numbers.1,class_numbers.2.1,show b 4=(78608:ℚ) by norm_num [b,D]] at hi
  have lo := witness 78608 17 289 (by decide) 11 (by decide +kernel) (by decide) (by decide +kernel)
  exact le_antisymm (hi.trans (by simp [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2)])) (by exact_mod_cast lo)

theorem rank_neg11 : Module.finrank ℤ (curve (-21296:ℚ)).toAffine.Point=1 := by
  have : Fact (Squarefree (D (partner (-3)))) := s33
  have : Fact (D (partner (-3))≠1) := n33
  have hi := BSDFermatClassRank.class_number_bound (-3)
  change Module.finrank ℤ (curve (b (-3))).toAffine.Point≤1+(NumberField.classNumber (K (-3))).factorization 3+(NumberField.classNumber (K 8)).factorization 3 at hi
  rw [class_numbers.2.2.1,class_numbers.2.2.2,show b (-3)=(-21296:ℚ) by norm_num [b,D]] at hi
  have lo := witness (-21296) 33 121 (by decide) 5 (by decide +kernel) (by decide) (by decide +kernel)
  exact le_antisymm (hi.trans (by simp)) (by exact_mod_cast lo)

end
end BSDFermatOddRanks

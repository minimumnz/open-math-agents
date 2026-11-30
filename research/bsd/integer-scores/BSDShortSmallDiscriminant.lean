import BSDShortDescentBound
import BSDShortRankWitness

/-! For an irreducible short cubic of squarefree negative discriminant of
absolute value at most 49, the rational rank is at most one. -/
namespace BSDShortSmallDiscriminant
open BSDShortCubicField BSDShortCubicIntegers BSDShortCubicIndex BSDShortDescentBound
open BSDRankZeroIsogenyClass BSDIdealSquareSupport NumberField NumberField.InfinitePlace
open WeierstrassCurve
open scoped NumberField nonZeroDivisors
noncomputable section

private theorem principal (K : Type*) [Field K] [NumberField K]
    (deg : Module.finrank ℚ K=3) (small : |NumberField.discr K|≤49) : IsPrincipalIdealRing (𝓞 K) := by
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le
  intro I hb
  have hr := card_add_two_mul_card_eq_rank K
  rw [deg] at hr
  have hp : (4/Real.pi:ℝ)<32/25 := (div_lt_div_iff₀ Real.pi_pos (by norm_num)).mpr (by linarith [Real.pi_gt_d2])
  have hpow : (4/Real.pi:ℝ)^(nrComplexPlaces K)<32/25 := by
    rcases (show nrComplexPlaces K=0 ∨ nrComplexPlaces K=1 by omega) with h|h <;> rw [h] <;> first | simpa using hp | norm_num
  have hs : Real.sqrt |(NumberField.discr K:ℝ)|≤7 := (Real.sqrt_le_left (by norm_num)).mpr (by exact_mod_cast small)
  rw [deg] at hb
  norm_num at hb
  have h2 : ((I:Ideal (𝓞 K)).absNorm:ℝ)<2 := by
    refine hb.trans_lt ?_
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0≤(4/Real.pi:ℝ)^(nrComplexPlaces K) by positivity)]
  have ne := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  have h2n : (I:Ideal (𝓞 K)).absNorm<2 := by exact_mod_cast h2
  have h1 : (I:Ideal (𝓞 K)).absNorm=1 := by omega
  rw [Ideal.absNorm_eq_one_iff.mp h1]
  exact ⟨1,by simp⟩

theorem unit_rank_of_neg (A B : ℤ) [Fact (Irreducible (f A B))] (neg : delta A B<0) :
    NumberField.Units.rank (F A B)=1 := by
  have dn : NumberField.discr (F A B)<0 := by
    by_contra! hn
    exact (not_le_of_gt neg) ((discr_index A B).symm ▸ mul_nonneg (sq_nonneg _) hn)
  have hc := card_add_two_mul_card_eq_rank (F A B)
  rw [field_degree] at hc
  have s := NumberField.sign_discr (F A B)
  rw [Int.sign_eq_neg_one_of_neg dn] at s
  have c : nrComplexPlaces (F A B)=1 := by
    by_contra! H
    rw [show nrComplexPlaces (F A B)=0 by omega] at s
    norm_num at s
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

theorem field_bound (A B : ℤ) [Fact (Irreducible (f A B))]
    (sf : Squarefree (delta A B)) (small : -49≤delta A B) (neg : delta A B<0) :
    Nat.card (TwoClasses (R A B))*2^NumberField.Units.rank (F A B)≤2 := by
  have u : IsUnit (indexDet A B) := sf _ ⟨NumberField.discr (F A B),by rw [discr_index,pow_two]⟩
  have disc : NumberField.discr (F A B)=delta A B := by
    have e := discr_index A B
    rcases Int.isUnit_iff.mp u with h|h <;> simpa [h] using e.symm
  let : IsPrincipalIdealRing (R A B) := principal (F A B) (field_degree A B) (by rw [disc,abs_of_neg neg]; omega)
  have ur := unit_rank_of_neg A B neg
  have card : Nat.card (ClassGroup (R A B))=1 := by
    exact (@Nat.card_eq_fintype_card (ClassGroup (R A B)) instFintypeClassGroupOfIsPrincipalIdealRing).trans (card_classGroup_eq_one (R:=R A B))
  have sub := Nat.card_le_card_of_injective (Subtype.val : TwoClasses (R A B) → ClassGroup (R A B)) Subtype.val_injective
  rw [card] at sub
  rw [ur]; omega

theorem rank_le_one (A B : ℤ) [Fact (Irreducible (f A B))] [(short A B).IsElliptic]
    (sf : Squarefree (delta A B)) (small : -49≤delta A B) (neg : delta A B<0) :
    Module.finrank ℤ (short A B).Point≤1 := by
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((squarefree_bound A B sf).trans (field_bound A B sf small neg))

private theorem example_rank (A B : ℤ) (x y : ℚ) (neg : delta A B<0) (small : -49≤delta A B)
    (sf : Squarefree (delta A B).natAbs) (irr : ∀ t : ZMod 2, t^3+A*t+B≠0)
    (pt : y^2=x^3+A*x+B) (test : BSDShortHalvingTest.test A x y=false) :
    Module.finrank ℤ (short A B).Point=1 := by
  have roots := BSDShortRankWitness.no_root_mod 2 irr
  let : Fact (Irreducible (f A B)) := ⟨BSDShortCubicField.irreducible roots⟩
  let : (short A B).IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]
    have eq : (short A B).Δ=16*(delta A B:ℚ) := by simp [short,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,delta]; ring
    rw [eq]; exact mul_ne_zero (by norm_num) (by exact_mod_cast neg.ne)
  have p := Affine.equation_iff_nonsingular.mp (BSDShortTwoDivision.equation.mpr pt)
  have lo := BSDShortRankWitness.rank_pos roots p (by rw [←BSDShortHalvingTest.test_iff p,test]; decide)
  have hi := rank_le_one A B (Int.squarefree_natAbs.mp sf) small neg
  omega

theorem rank_neg_one_one : Module.finrank ℤ (short (-1) (1)).Point=1 :=
  example_rank (-1) (1) 0 1 (by decide) (by decide)
    (by change Squarefree (23:ℕ); exact (by decide : Nat.Prime 23).squarefree) (by decide) (by norm_num) (by decide)

theorem rank_one_one : Module.finrank ℤ (short (1) (1)).Point=1 :=
  example_rank (1) (1) 0 1 (by decide) (by decide)
    (by change Squarefree (31:ℕ); exact (by decide : Nat.Prime 31).squarefree) (by decide) (by norm_num) (by decide)

theorem rank_one_neg_one : Module.finrank ℤ (short (1) (-1)).Point=1 :=
  example_rank (1) (-1) 1 1 (by decide) (by decide)
    (by change Squarefree (31:ℕ); exact (by decide : Nat.Prime 31).squarefree) (by decide) (by norm_num) (by decide)

theorem rank_m17_27 : Module.finrank ℤ (short (-17) (27)).Point=1 :=
  example_rank (-17) (27) 2 1 (by decide) (by decide)
    (by change Squarefree (31:ℕ); exact (by decide : Nat.Prime 31).squarefree) (by decide) (by norm_num) (by decide)

theorem rank_m55_157 : Module.finrank ℤ (short (-55) (157)).Point=1 :=
  example_rank (-55) (157) 4 1 (by decide) (by decide)
    (by change Squarefree (23:ℕ); exact (by decide : Nat.Prime 23).squarefree) (by decide) (by norm_num) (by decide)

end
end BSDShortSmallDiscriminant

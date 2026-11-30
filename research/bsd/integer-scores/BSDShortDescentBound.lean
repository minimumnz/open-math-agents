import BSDCubicDescentCount
import BSDCubicGoodPrimes
import BSDShortCubicIndex
import BSDShortCubicRank

/-! The cubic two-descent bound for an integral short Weierstrass equation with
irreducible cubic. Only prime ideals above the index of the power order occur. -/
namespace BSDShortDescentBound
open BSDShortCubicField BSDShortCubicIntegers BSDShortCubicIndex BSDShortCubicKummer
open BSDRankZeroIsogenyClass BSDIdealSquareSupport NumberField UniqueFactorizationMonoid
open WeierstrassCurve
open scoped NumberField
noncomputable section
variable (A B : ℤ) [Fact (Irreducible (f A B))]

theorem field_degree : Module.finrank ℚ (F A B)=3 := by
  simpa using Module.finrank_eq_card_basis (basis A B)

def numerator : (short A B).Point → R A B
  | .zero => 1
  | .some x _ _ => x.num-x.den*root A B

private theorem scaled (x : ℚ) :
    (((x.num:R A B)-x.den*root A B : R A B):F A B)=(x.den:F A B)*((x:F A B)-θ A B) := by
  have eq := congrArg (algebraMap ℚ (F A B)) (Rat.mul_den_eq_num x)
  simp only [map_mul,map_natCast,map_intCast,eq_ratCast] at eq
  change algebraMap (R A B) (F A B) _=_
  simp only [map_sub,map_mul,map_intCast,map_natCast]
  change (x.num:F A B)-x.den*θ A B=_
  linear_combination -eq

theorem numerator_ne (P : (short A B).Point) : numerator A B P≠0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y p =>
    intro h
    have eq := congrArg (algebraMap (R A B) (F A B)) h
    change (((x.num:R A B)-x.den*root A B : R A B):F A B)=0 at eq
    rw [scaled] at eq
    exact mul_ne_zero (by exact_mod_cast x.den_ne_zero) (diff_ne_zero A B x) eq

theorem norm_pos (P : (short A B).Point) : 0<Algebra.norm ℚ (numerator A B P:F A B) := by
  have nz : (numerator A B P:F A B)≠0 := by exact_mod_cast numerator_ne A B P
  have hn := (Algebra.norm_ne_zero_iff (R:=ℚ)).mpr nz
  apply lt_of_le_of_ne _ (Ne.symm hn)
  rw [←Algebra.coe_norm_int]
  cases P with
  | zero => simp [numerator]
  | some x y p =>
    rw [numerator,point_norm A B (BSDShortTwoDivision.equation.mp p.1)]
    positivity

def exceptional : Finset (Ideal (R A B)) := by
  classical
  exact (normalizedFactors (Ideal.span {(indexDet A B:R A B)})).toFinset

theorem class_eq (P : (short A B).Point) :
    proj (F A B) (Units.mk0 (numerator A B P:F A B) (by exact_mod_cast numerator_ne A B P))=
      pointClass (diff_ne_zero A B) P := by
  cases P with
  | zero => change proj _ _=1; rw [trivial_iff]; exact ⟨1,by simp [numerator]⟩
  | some x y p =>
    obtain ⟨n,hn,hx,_,_,_⟩ := BSDShortIntegralPoints.primitive (BSDShortTwoDivision.equation.mp p.1)
    let u := Units.mk0 (n:F A B) (by exact_mod_cast hn.ne')
    have eq : Units.mk0 (numerator A B (.some x y p):F A B) (by exact_mod_cast numerator_ne A B (.some x y p))=
        u^2*Units.mk0 ((x:F A B)-θ A B) (diff_ne_zero A B x) := by
      apply Units.ext
      change (((x.num:R A B)-x.den*root A B : R A B):F A B)=(n:F A B)^2*_
      rw [scaled,hx,Nat.cast_pow]; rfl
    change proj _ _=proj _ _
    rw [eq,map_mul,map_pow,exponent,one_mul]

variable [(short A B).IsElliptic]

theorem index_ne_zero : indexDet A B≠0 := by
  intro h
  have d := discr_index A B
  rw [h,zero_pow (by decide : 2≠0),zero_mul] at d
  apply (short A B).isUnit_Δ.ne_zero
  have eq : (short A B).Δ=16*(delta A B:ℚ) := by
    simp [short,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,delta]; ring
  simp [eq,d]

theorem has_factor (P : (short A B).Point) : Nonempty (Factor (exceptional A B) (numerator A B P)) := by
  classical
  apply factor (numerator_ne A B P)
  intro Q hQ
  cases P with
  | zero => change Even ((normalizedFactors (Ideal.span {(1:R A B)})).count Q); rw [Ideal.span_singleton_one,←Ideal.one_eq_top]; rw [normalizedFactors_one]; exact ⟨0,rfl⟩
  | some x y p =>
    let θ := root A B
    let I := BSDCubicGoodPrimes.I θ x.num x.den
    have nz : I≠0 := by simpa [I,BSDCubicGoodPrimes.I,θ,numerator] using numerator_ne A B (.some x y p)
    by_cases hp : Prime Q
    · apply BSDCubicGoodPrimes.even_away (coordinates A B) x.reduced nz (s:=y.num.natAbs)
      · rw [BSDCubicGoodPrimes.I,Ideal.absNorm_span_singleton,point_norm A B (BSDShortTwoDivision.equation.mp p.1),Int.natAbs_pow]
      · intro dv
        exact hQ (Multiset.mem_toFinset.mpr ((mem_normalizedFactors_iff (by
          simpa using (show (indexDet A B:R A B)≠0 by exact_mod_cast index_ne_zero A B))).mpr ⟨hp,dv⟩))
    · change Even ((normalizedFactors I).count Q)
      rw [Multiset.count_eq_zero.mpr (fun h ↦ hp ((mem_normalizedFactors_iff nz).mp h).1)]
      exact ⟨0,rfl⟩

theorem rank_bound : 2^Module.finrank ℤ (short A B).Point ≤
    2^(exceptional A B).card*(Nat.card (TwoClasses (R A B))*2^NumberField.Units.rank (F A B)) := by
  classical
  let T := (BSDShortCubicRank.descent A B).range
  let : Finite T := BSDShortCubicRank.finite_image A B
  let pick (i : T) := Classical.choose i.prop
  have rep (i : T) : BSDShortCubicRank.descent A B (pick i)=i.val := Classical.choose_spec i.prop
  rw [←BSDShortCubicRank.image_card A B]
  apply BSDCubicDescentCount.bound (T:=T) (by rw [field_degree]; decide) _
    (fun i ↦ numerator A B (pick i)) (fun i ↦ numerator_ne A B _) (fun i ↦ (has_factor A B (pick i)).some)
  intro i j H
  obtain ⟨w,he|he⟩ := H
  · have hw : w≠0 := by rintro rfl; exact numerator_ne A B (pick i) (by simpa using he)
    let v := Units.mk0 w hw
    have eq : Units.mk0 (numerator A B (pick i):F A B) (by exact_mod_cast numerator_ne A B (pick i))=
        Units.mk0 (numerator A B (pick j):F A B) (by exact_mod_cast numerator_ne A B (pick j))*v^2 := Units.ext he
    apply Subtype.ext
    rw [←rep i,←rep j]
    change pointClass (diff_ne_zero A B) (pick i)=pointClass (diff_ne_zero A B) (pick j)
    rw [←class_eq,←class_eq,eq,map_mul,map_pow,exponent,mul_one]
  · have E := congrArg (Algebra.norm ℚ) he
    have sign : Algebra.norm ℚ (-(1:F A B))= -1 := by
      have h := Algebra.norm_algebraMap (S:=F A B) (-1:ℚ)
      rw [field_degree] at h; norm_num at h; exact h
    rw [show -(numerator A B (pick j):F A B)=(-1)*(numerator A B (pick j):F A B) by ring,
      map_mul,map_mul,map_pow,sign] at E
    nlinarith [norm_pos A B (pick i),norm_pos A B (pick j),sq_nonneg (Algebra.norm ℚ w),
      mul_nonneg (norm_pos A B (pick j)).le (sq_nonneg (Algebra.norm ℚ w))]

omit [(short A B).IsElliptic] in
theorem exceptional_eq_empty (h : Squarefree (delta A B)) : exceptional A B=∅ := by
  have u : IsUnit (indexDet A B) := h _ ⟨NumberField.discr (F A B),by rw [discr_index,pow_two]⟩
  have v : IsUnit (indexDet A B:R A B) := u.map (Int.castRingHom _)
  unfold exceptional; rw [Ideal.span_singleton_eq_top.mpr v,←Ideal.one_eq_top]; rw [normalizedFactors_one]; rfl

theorem squarefree_bound (h : Squarefree (delta A B)) :
    2^Module.finrank ℤ (short A B).Point ≤ Nat.card (TwoClasses (R A B))*2^NumberField.Units.rank (F A B) := by
  simpa [exceptional_eq_empty A B h] using rank_bound A B

end
end BSDShortDescentBound

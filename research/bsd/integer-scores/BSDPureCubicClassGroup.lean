import BSDPureCubicIntegers

/-! Minkowski's theorem and the pure cubic integral basis give class number one. -/
namespace BSDPureCubicClassGroup
open BSDPureCubicField BSDPureCubicIntegers NumberField
open scoped NumberField Matrix nonZeroDivisors
noncomputable section

private def lin : (Fin 3 → ℤ) →ₗ[ℤ] R where
  toFun v := element (v 0) (v 1) (v 2)
  map_add' := by intro v w; simp [element]; ring
  map_smul' := by intro s v; simp [element,Algebra.smul_def]; ring

private theorem bij : Function.Bijective lin := by
  constructor
  · intro v w h; obtain ⟨h1,h2,h3⟩ := unique h
    funext i; fin_cases i <;> assumption
  · intro z; obtain ⟨a,b,c,rfl⟩ := coordinates z
    exact ⟨![a,b,c],rfl⟩

def integralBasis : Module.Basis (Fin 3) ℤ R := Module.Basis.ofEquivFun (LinearEquiv.ofBijective lin bij).symm

theorem basis_val (i : Fin 3) : integralBasis i=root^i.val := by
  rw [integralBasis,Module.Basis.coe_ofEquivFun]; change lin _=_
  fin_cases i <;> simp [lin,element]

theorem degree : Module.finrank ℚ K=3 := by simpa using Module.finrank_eq_card_basis BSDPureCubicField.basis

theorem discriminant : NumberField.discr K= -108 := by
  rw [←NumberField.discr_eq_discr K integralBasis,Algebra.discr_def]
  have tr (n : ℕ) : ((Algebra.trace ℤ R (root^n):ℤ):ℚ)=Algebra.trace ℚ K (α^n) := Algebra.coe_trace_int _
  have t0 : Algebra.trace ℚ K 1=3 := by simpa [elt] using trace 1 0 0
  have t1 : Algebra.trace ℚ K α=0 := by simpa [elt] using trace 0 1 0
  have t2 : Algebra.trace ℚ K (α^2)=0 := by simpa [elt] using trace 0 0 1
  have t3 : Algebra.trace ℚ K (α^3)=6 := by rw [cube]; simpa [elt] using (show Algebra.trace ℚ K (elt 2 0 0)=6 by rw [trace]; norm_num)
  have t4 : Algebra.trace ℚ K (α^4)=0 := by rw [pow_succ,cube]; simpa [elt] using trace 0 2 0
  have cols : Algebra.traceMatrix ℤ (⇑integralBasis)=!![3,0,0;0,0,6;0,6,0] := by
    ext i j
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,basis_val,basis_val,←pow_add]
    apply Int.cast_injective (α:=ℚ); rw [tr]
    fin_cases i <;> fin_cases j <;> norm_num [t0,t1,t2,t3,t4]
  rw [cols,Matrix.det_fin_three]; decide

theorem principal : IsPrincipalIdealRing R := by
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le
  intro I hb
  have hr := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [degree] at hr
  have hq : 0<(Real.pi:ℝ) := Real.pi_pos
  have hπ : (4/Real.pi:ℝ)<32/25 := (div_lt_div_iff₀ hq (by norm_num)).mpr (by linarith [Real.pi_gt_d2])
  have hpow : (4/Real.pi:ℝ)^NumberField.InfinitePlace.nrComplexPlaces K<32/25 := by
    rcases (show NumberField.InfinitePlace.nrComplexPlaces K=0 ∨ NumberField.InfinitePlace.nrComplexPlaces K=1 by omega) with h|h <;> rw [h] <;> first | simpa using hπ | norm_num
  rw [degree,discriminant] at hb
  norm_num at hb
  have hs : Real.sqrt 108 < 21/2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h3 : ((I:Ideal R).absNorm:ℝ)<3 := by
    refine hb.trans_lt ?_
    nlinarith [mul_lt_mul_of_pos_left hs (show 0<(4/Real.pi:ℝ)^NumberField.InfinitePlace.nrComplexPlaces K by positivity),
      mul_lt_mul_of_pos_right hpow (show (0:ℝ)<21/2 by norm_num)]
  have hn : (I:Ideal R).absNorm<3 := by exact_mod_cast h3
  have hn0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  rcases (show (I:Ideal R).absNorm=1 ∨ (I:Ideal R).absNorm=2 by omega) with h|h
  · rw [Ideal.absNorm_eq_one_iff.mp h]; exact ⟨1,by simp⟩
  · have prime : (I:Ideal R).IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [h]; exact (Nat.prime_iff.mp Nat.prime_two).irreducible)
    have h2 : root^3∈(I:Ideal R) := by rw [root_cube]; simpa [h] using Ideal.absNorm_mem (I:Ideal R)
    have dv : (I:Ideal R)∣Ideal.span {root} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (prime.mem_of_pow_mem 3 h2))
    obtain ⟨J,hJ⟩ := dv
    have hN : (Ideal.span {root}).absNorm=2 := by
      rw [Ideal.absNorm_span_singleton]
      have e : root=element 0 1 0 := by simp [element]
      rw [e,norm_int]; decide
    rw [hJ,map_mul,h] at hN
    rw [Ideal.absNorm_eq_one_iff.mp (show J.absNorm=1 by omega),Ideal.mul_top] at hJ
    exact ⟨root,hJ.symm⟩

end
end BSDPureCubicClassGroup

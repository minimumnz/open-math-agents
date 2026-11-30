import BSDMordellHalfOrder
import BSDMordellUnits61

/-! Class number one for ℚ(√61), and the ideal part of real three-descent. -/
namespace BSDMordellClass61
open QuadraticNumberFields BSDMordellHalfOrder
open scoped NumberField nonZeroDivisors
instance sf : Fact (Squarefree (D 15)) := by
  constructor; apply Int.squarefree_natAbs.mp; exact (by norm_num : Nat.Prime 61).squarefree
instance neone : Fact (D 15≠1) := ⟨by decide⟩
private abbrev R := S 15

private theorem norm_pair (a b : ℤ) :
    (Ideal.span {(a:R)+b*w 15}).absNorm=(a^2+a*b-15*b^2).natAbs := by
  rw [Ideal.absNorm_span_singleton]
  congr 1
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int (K:=K 15),Qsqrtd.algebraNorm_ratAlgebra_eq_qsqrtdNorm]
  have h := @QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zOnePlusSqrtOverTwo_of_eq_apply 15 sf neone (show R from (a:R)+(b:R)*w 15)
  change ZOnePlusSqrtdOverTwo.toQsqrtdHom 15 (basisEquiv 15 ((a:R)+b*w 15))=_ at h
  refine (congrArg Qsqrtd.norm h.symm).trans ?_
  rw [QuadraticNumberFields.RingOfIntegers.norm_zOnePlusSqrtOverTwo_toQsqrtd]
  simp only [map_add,map_mul,map_intCast,basis_w]
  simp [QuadraticAlgebra.norm_def]
  <;> ring

private theorem bound : Qsqrtd.minkowskiBound (D 15) < 4 := by
  rw [Qsqrtd.minkowskiBound,Qsqrtd.nrComplexPlaces_eq_zero_of_pos _ (by decide),
    QuadraticNumberFields.RingOfIntegers.discr_of_mod_four_eq_one _ (by decide)]
  norm_num [D]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤61)]

private theorem inert {P : Ideal R} (hP : P.absNorm=2) : False := by
  letI : Finite (R ⧸ P) := (Ideal.absNorm_ne_zero_iff _).mp (by omega)
  letI : Fintype (R ⧸ P) := Fintype.ofFinite _
  have hc : Fintype.card (R ⧸ P)=2 := by rw [←Nat.card_eq_fintype_card]; exact hP
  let f := (ZMod.ringEquivOfPrime (R ⧸ P) Nat.prime_two hc).symm.toRingHom.comp (Ideal.Quotient.mk P)
  have H : (f (w 15))^2=f (w 15)+15 := by simpa only [map_pow,map_add,map_intCast,Int.cast_ofNat,map_ofNat] using congrArg f (w_sq 15)
  exact (by decide : ∀ x : ZMod 2, x^2 ≠x+15) _ H

private theorem norm_three {P : Ideal R} (hp : P.IsPrime) (hn : P.absNorm=3) : P.IsPrincipal := by
  have hm : (3:R)∈P := by simpa [hn] using Ideal.absNorm_mem P
  have prod : (3+w 15)*(4-w 15) = (-3:R) := by linear_combination -(w_sq 15)
  have H := hp.mem_or_mem (prod.symm ▸ P.neg_mem hm)
  have principal (v : R) (hv : v∈P) (hN : (Ideal.span {v}).absNorm=3) : P.IsPrincipal := by
    let I := Ideal.span {v}
    have hI : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [show Ideal.absNorm I=3 from hN]; exact (Nat.prime_iff.mp (by decide : Nat.Prime 3)).irreducible)
    have h0 : I≠⊥ := by intro HH; change Ideal.absNorm I=3 at hN; rw [HH] at hN; simpa using hN
    have he := (hI.isMaximal h0).eq_of_le hp.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr hv)
    exact ⟨v,he.symm⟩
  rcases H with h|h
  · apply principal _ h; simpa using norm_pair 3 1
  · apply principal _ h; simpa [sub_eq_add_neg] using norm_pair 4 (-1)

theorem classNumber : NumberField.classNumber (K 15)=1 := by
  apply Qsqrtd.classNumber_eq_one_of_forall_le_minkowskiBound_isPrincipal
  intro P hp h0 hb
  have hn : P.absNorm≠0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨P,mem_nonZeroDivisors_iff_ne_zero.mpr h0⟩
  have h1 : P.absNorm≠1 := fun h ↦ hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h4 : P.absNorm<4 := by exact_mod_cast hb.trans_lt bound
  by_cases h2 : P.absNorm=2
  · exact (inert h2).elim
  · exact norm_three hp (by omega)

private theorem stable_two {P : Ideal R} (hm : (2:R)∈P) : P.map (conj 15)=P := by
  apply stable_of_closed
  intro r hr
  obtain ⟨a,b,rfl⟩ := basis 15 r
  rw [map_add,map_mul,map_intCast,map_intCast,conj_w]
  have H (m : ℤ) (h : (m:ZMod 2)=0) : (m:R)∈P := by
    obtain ⟨j,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mp h
    simpa using P.mul_mem_right (j:R) hm
  have hA : ((a^2-a+15*b^2-b:ℤ):R)∈P := by
    apply H; push_cast; exact (by decide : ∀ x y : ZMod 2, x^2-x+15*y^2-y=0) _ _
  have hB : ((2*a*b+b^2+b:ℤ):R)∈P := by
    apply H; push_cast; exact (by decide : ∀ x y : ZMod 2, 2*x*y+y^2+y=0) _ _
  convert P.sub_mem (Ideal.pow_mem_of_mem P hr 2 (by decide)) (P.add_mem hA (P.mul_mem_right (w 15) hB)) using 1
  push_cast; linear_combination -(b:R)^2*w_sq 15

theorem real_classes {x y : ℚ} (pt : y^2=x^3+(D 15:ℚ)^3) :
    ∃ t : ℕ, 0<t ∧ y.den=t^3 ∧ BSDMordellUnits61.Classes (basisEquiv 15 (numerator 15 y.num t)) := by
  obtain ⟨t,ht,hy,hc,he⟩ := data_of_point 15 pt
  have nz := numerator_ne_zero 15 y.num (t:ℤ) (by exact_mod_cast ht.ne')
  obtain ⟨I,hI⟩ := BSDMordellConjugateFactors.span_cube_of_fixed (conj 15) nz he (by
    intro P hp ha hb
    rcases common 15 hc hp ha hb with h|h
    · exact stable_two h
    · exact stable_at_rad 15 h)
  have cop : Nat.Coprime 3 (NumberField.classNumber (K 15)) := by rw [classNumber]; decide
  obtain ⟨u,v,hv⟩ := BSDMordellCubicIdeals.unit_times_cube cop hI
  refine ⟨t,ht,hy,?_⟩
  rw [hv,map_mul,map_pow]
  exact BSDMordellUnits61.unit_product (Units.map (basisEquiv 15).toMonoidHom u) _

end BSDMordellClass61

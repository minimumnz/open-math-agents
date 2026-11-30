import BSDMordellPrimes183
import BSDMordellHalfCube

/-! Triviality of the companion Kummer class at −183. -/
namespace BSDMordellImag183
open BSDMordellHalfOrder BSDMordellPrimes183 BSDMordellCubicObstructions
abbrev K0 := K (-46)
private noncomputable def inc : R →+* K0 :=
  (ZOnePlusSqrtdOverTwo.toQsqrtdHom (-46)).comp (basisEquiv (-46)).toRingHom
private theorem inc_w : inc W=⟨1/2,1/2⟩ := by
  change ZOnePlusSqrtdOverTwo.toQsqrtdHom (-46) (basisEquiv (-46) W)=_
  rw [basis_w]
  ext <;> norm_num [ZOnePlusSqrtdOverTwo.toQsqrtdHom,ZOnePlusSqrtdOverTwo.toQsqrtdFun]
private theorem img : inc g=⟨58,2⟩ := by
  rw [g,l,map_mul,map_add,map_ofNat,map_ofNat,inc_w]
  ext <;> norm_num [QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
private theorem img' : inc (F g)=⟨58,-2⟩ := by
  rw [g,map_mul,map_ofNat,fl,map_mul,map_ofNat,map_sub,map_ofNat,inc_w]
  ext <;> norm_num [QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
private theorem inc_num (n t : ℤ) : inc (numerator (-46) n t)=⟨(n:ℚ),(-183)*(t:ℚ)^3⟩ := by
  have h := @QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zOnePlusSqrtOverTwo_of_eq_apply (-46) sf neone (numerator (-46) n t)
  exact h.trans (numerator_coe (-46) n t)

set_option backward.isDefEq.respectTransparency false in
private theorem off {n t : ℚ} (ht : t≠0) (v : K0) :
    (⟨n,-183*t^3⟩ : K0) ≠ inc g*v^3 ∧ (⟨n,-183*t^3⟩ : K0) ≠ inc (F g)*v^3 := by
  constructor <;> intro h
  · rw [img] at h
    have hi := congrArg QuadraticAlgebra.im h
    simp [pow_succ,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_mul,K0,K,D] at hi
    apply imaginary_neg183 (2*(v.re/t)) (2*(v.im/t))
    unfold coeff; field_simp [ht]; linear_combination -4*hi
  · rw [img'] at h
    have hi := congrArg QuadraticAlgebra.im h
    simp [pow_succ,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_mul,K0,K,D] at hi
    apply imaginary_neg183 (-2*(v.re/t)) (2*(v.im/t))
    unfold coeff; field_simp [ht]; linear_combination -4*hi

private theorem unit_sign (u : Rˣ) : (u:R)=1 ∨ (u:R)= -1 := by
  let e := basisEquiv (-46)
  have hu := u.isUnit.map e.toRingHom
  rcases (QuadraticNumberFields.Units.isUnit_zOnePlusSqrtOverTwo_iff_of_le_neg_two (by decide : (-46:ℤ)≤ -2) _).mp hu with h|h
  · exact Or.inl (e.injective (by simpa using h))
  · exact Or.inr (e.injective (by simpa using h))

theorem cube : BSDMordellCubicLift.CubeCondition ((-183)^3) := by
  intro x y pt
  obtain ⟨t,ht,hy,cop,hn⟩ := data_of_point (-46) (show y^2=x^3+(D (-46):ℚ)^3 from pt)
  let z := numerator (-46) y.num (t:ℤ)
  have hz : z≠0 := numerator_ne_zero (-46) _ _ (by exact_mod_cast ht.ne')
  have rt : (t:ℚ)≠0 := by exact_mod_cast ht.ne'
  obtain ⟨gp,gq,ga⟩ := exps
  obtain ⟨j,hj,I,hI⟩ := BSDMordellSplitDescent.correction F (z:=z) hz gnz hn primeP primeQ swap gp gq
    (fun L _ hP hQ ↦ ga L hP hQ) (by
      intro L hp hP hQ ha hb
      rcases common (-46) cop hp ha hb with h|h
      · exact (common_away hp hP hQ h).elim
      · exact stable_at_rad (-46) h)
  have hc : Nat.Coprime 3 (NumberField.classNumber K0) := by
    change Nat.Coprime 3 (NumberField.classNumber (Qsqrtd ((-183:ℤ):ℚ)))
    rw [BSDMordellDescentClasses.classNumber_neg183]; decide
  obtain ⟨u,v,hv⟩ := BSDMordellCubicIdeals.unit_times_cube hc hI
  have cu : ∃ v : R, g^j*z=v^3 := by
    rcases unit_sign u with h|h
    · exact ⟨v,by simpa [h] using hv⟩
    · exact ⟨-v,by rw [hv,h]; ring⟩
  obtain ⟨a,ha⟩ := cu
  have he := congrArg inc ha
  simp only [map_mul,map_pow] at he
  have iz : inc z=(⟨(y.num:ℚ),-183*(t:ℚ)^3⟩ : K0) := by simpa only [Int.cast_natCast] using inc_num y.num t
  have norm : inc g*inc (F g)=16^3 := by simpa only [map_mul,map_ofNat,map_pow] using congrArg inc ng
  have nn : inc g≠0 := by intro H; rw [H,zero_mul] at norm; norm_num at norm
  interval_cases j
  · rw [pow_zero,one_mul,iz] at he
    exact BSDMordellHalfCube.of_cube (d:=-183) (by decide) ht hy _ he
  · apply ((off (n:=(y.num:ℚ)) rt (inc a/16)).2 ?_).elim
    rw [←iz]; field_simp
    rw [pow_one] at he
    linear_combination inc (F g)*he - (inc z)*norm
  · apply ((off (n:=(y.num:ℚ)) rt (inc a/inc g)).1 ?_).elim
    rw [←iz]; field_simp [nn]
    linear_combination he

end BSDMordellImag183

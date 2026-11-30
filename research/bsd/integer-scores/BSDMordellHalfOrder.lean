import BSDMordellOrdinaryDescent
import QuadraticNumberFields.ClassGroup.Minkowski

/-! Coordinates of a Mordell descent in the quadratic order ℤ[(1+√d)/2]. -/
namespace BSDMordellHalfOrder
open QuadraticNumberFields BSDMordellCubicIdeals
open scoped NumberField
def D (k : ℤ) := 1+4*k
abbrev K (k : ℤ) := Qsqrtd ((D k:ℤ):ℚ)
abbrev A (k : ℤ) := ZOnePlusSqrtdOverTwo k
variable (k : ℤ) [Fact (Squarefree (D k))] [Fact (D k≠1)]
abbrev S (k : ℤ) [Fact (Squarefree (D k))] [Fact (D k≠1)] := 𝓞 (K k)
noncomputable def basisEquiv : S k ≃+* A k :=
  QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zOnePlusSqrtOverTwo_of_eq _ k rfl
noncomputable def w : S k := (basisEquiv k).symm ⟨0,1⟩
noncomputable def rad : S k := 2*w k-1
noncomputable def conj : S k ≃+* S k := ((basisEquiv k).trans (starRingAut (R:=A k))).trans (basisEquiv k).symm
theorem basis_w : basisEquiv k (w k)=⟨0,1⟩ := (basisEquiv k).apply_symm_apply _
theorem basis (s : S k) : ∃ a b : ℤ, s=(a:S k)+b*w k := by
  let e := basisEquiv k
  refine ⟨(e s).re,(e s).im,e.injective ?_⟩
  rw [map_add,map_mul,map_intCast,map_intCast,show e (w k)=⟨0,1⟩ from basis_w k]
  ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
theorem w_sq : (w k)^2=w k+(k:S k) := by
  apply (basisEquiv k).injective
  rw [map_pow,map_add,map_intCast,basis_w]
  ext <;> simp [pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
theorem rad_sq : (rad k)^2=(D k:S k) := by
  have h : (D k:S k) = 1+4*(k:S k) := by
    change ((1+4*k:ℤ):S k)=_
    simp only [Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat]
  rw [h,rad]; linear_combination 4*w_sq k
theorem conj_w : conj k (w k)=1-w k := by
  apply (basisEquiv k).injective
  change basisEquiv k ((basisEquiv k).symm (star (basisEquiv k (w k))))=_
  rw [RingEquiv.apply_symm_apply,map_sub,map_one,basis_w]
  ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
theorem conj_rad : conj k (rad k)= -rad k := by
  simp only [rad,map_sub,map_mul,map_ofNat,map_one,conj_w]; ring
theorem invol (s : S k) : conj k (conj k s)=s := by simp [conj]
theorem mapped_rad : ((rad k:S k):K k) = ⟨0,1⟩ := by
  have h := @QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zOnePlusSqrtOverTwo_of_eq_apply k (inferInstance : Fact (Squarefree (D k))) (inferInstance : Fact (D k≠1)) (rad k)
  change ZOnePlusSqrtdOverTwo.toQsqrtdHom k (basisEquiv k (rad k))=_ at h
  refine h.symm.trans ?_
  simp only [rad,map_sub,map_ofNat,map_mul,map_one,basis_w]
  ext <;> norm_num [QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,ZOnePlusSqrtdOverTwo.toQsqrtdHom,ZOnePlusSqrtdOverTwo.toQsqrtdFun,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
noncomputable def numerator (n t : ℤ) : S k := (n:S k)+(D k:S k)*(t:S k)^3*rad k
theorem numerator_coe (n t : ℤ) : ((numerator k n t:S k):K k)=⟨(n:ℚ),(D k:ℚ)*(t:ℚ)^3⟩ := by
  unfold numerator
  change ((n:K k)+(D k:K k)*(t:K k)^3*((rad k:S k):K k))=_
  rw [mapped_rad]
  ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,pow_succ]
theorem numerator_ne_zero (n t : ℤ) (ht : t≠0) : numerator k n t≠0 := by
  intro H
  have hh := congrArg (fun z : S k ↦ (z:K k).im) H
  simp only [numerator_coe] at hh
  change (D k:ℚ)*(t:ℚ)^3=0 at hh
  have hd : D k≠0 := (Fact.out : Squarefree (D k)).ne_zero
  exact (mul_ne_zero (by exact_mod_cast hd) (pow_ne_zero 3 (by exact_mod_cast ht))) hh
theorem data_of_point {x y : ℚ} (pt : y^2=x^3+(D k:ℚ)^3) :
    ∃ t : ℕ, 0<t ∧ y.den=t^3 ∧ IsCoprime y.num (t:ℤ) ∧
      numerator k y.num t * conj k (numerator k y.num t)=(x.num:S k)^3 := by
  obtain ⟨t,ht,hx,hy,hcop⟩ := denominators (b:=(D k)^3) (by simpa using pt)
  refine ⟨t,ht,hy,Int.isCoprime_iff_gcd_eq_one.mpr hcop,?_⟩
  have eqn : y.num^2=x.num^3+(D k)^3*(t:ℤ)^6 := by
    apply Int.cast_injective (α:=ℚ)
    have X := Rat.mul_den_eq_num x; have Y := Rat.mul_den_eq_num y
    rw [hx] at X; rw [hy] at Y
    push_cast at X Y ⊢; rw [←X,←Y]; linear_combination (t:ℚ)^6*pt
  have e : (y.num:S k)^2=(x.num:S k)^3+(D k:S k)^3*(t:S k)^6 := by simpa using congrArg (Int.castRingHom (S k)) eqn
  simp only [numerator,map_add,map_mul,map_intCast,map_pow,conj_rad]
  simp only [Int.cast_natCast]
  linear_combination e-(D k:S k)^2*(t:S k)^6*rad_sq k

/-- Common prime factors away from two contain the square root of d. -/
theorem common {n t : ℤ} (cop : IsCoprime n t) {P : Ideal (S k)} (hp : P.IsPrime)
    (ha : numerator k n t∈P) (hb : conj k (numerator k n t)∈P) : (2:S k)∈P ∨ rad k∈P := by
  have hdiff : (2:S k)*(D k:S k)*(t:S k)^3*rad k∈P := by
    convert P.sub_mem ha hb using 1
    simp only [numerator,map_add,map_intCast,map_mul,map_pow,conj_rad]; ring
  have ht : (t:S k)∉P := by
    intro h
    have H := P.mul_mem_right (rad k) (P.mul_mem_left (D k:S k) (Ideal.pow_mem_of_mem P h 3 (by decide)))
    have hn : (n:S k)∈P := by simpa [numerator] using P.sub_mem ha H
    obtain ⟨a,b,e⟩ := cop
    have h1 : (1:S k)∈P := by
      rw [←show (a:S k)*n+b*t=1 by simpa using congrArg (Int.castRingHom (S k)) e]
      exact P.add_mem (P.mul_mem_left _ hn) (P.mul_mem_left _ h)
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  rcases hp.mem_or_mem hdiff with h|h
  · rcases hp.mem_or_mem h with h|h
    · rcases hp.mem_or_mem h with h|h
      · exact Or.inl h
      · exact Or.inr (hp.mem_of_pow_mem 2 ((rad_sq k).symm ▸ h))
    · exact (ht (hp.mem_of_pow_mem 3 h)).elim
  · exact Or.inr h

theorem stable_of_closed {P : Ideal (S k)} (h : ∀ r∈P, conj k r∈P) : P.map (conj k)=P := by
  ext r; rw [Ideal.mem_map_of_equiv]
  exact ⟨fun ⟨a,ha,e⟩ ↦ e ▸ h a ha, fun hr ↦ ⟨conj k r,h r hr,invol k r⟩⟩
theorem stable_at_rad {P : Ideal (S k)} (h : rad k∈P) : P.map (conj k)=P := by
  apply stable_of_closed
  intro r hr
  obtain ⟨a,b,rfl⟩ := basis k r
  rw [map_add,map_mul,map_intCast,map_intCast,conj_w]
  convert P.sub_mem hr (P.mul_mem_left (b:S k) h) using 1
  unfold rad; ring

end BSDMordellHalfOrder

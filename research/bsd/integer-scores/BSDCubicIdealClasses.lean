import BSDMordellCubicIdeals

/-! Integral generators of ideal cubes classified by three-torsion in the ideal class group. -/
namespace BSDCubicIdealClasses
open scoped nonZeroDivisors
open UniqueFactorizationMonoid
noncomputable section
variable (R : Type*) [CommRing R] [IsDedekindDomain R]

abbrev Torsion := (powMonoidHom (α:=ClassGroup R) 3).ker

structure Representative where
  ideal : (Ideal R)⁰
  gen : R
  cube : (ideal : Ideal R)^3=Ideal.span {gen}

variable {R}

theorem Representative.ne_zero (a : Representative R) : a.gen≠0 := by
  intro h
  have e := a.cube
  rw [h,Ideal.span_singleton_zero] at e
  exact (pow_ne_zero 3 (mem_nonZeroDivisors_iff_ne_zero.mp a.ideal.prop)) e

def Representative.cl (a : Representative R) : Torsion R := by
  refine ⟨ClassGroup.mk0 a.ideal,?_⟩
  change (ClassGroup.mk0 a.ideal)^3=1
  rw [←map_pow]
  exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨a.gen,a.cube⟩

theorem surjective : Function.Surjective (Representative.cl (R:=R)) := by
  intro c
  obtain ⟨I,hI⟩ := ClassGroup.mk0_surjective c.val
  have he := c.prop
  change c.val^3=1 at he
  rw [←hI,←map_pow] at he
  obtain ⟨z,hz⟩ := ((ClassGroup.mk0_eq_one_iff _).mp he).principal
  exact ⟨⟨I,z,hz⟩,Subtype.ext hI⟩

def rep (c : Torsion R) : Representative R := (surjective c).choose

theorem class_rep (c : Torsion R) : (rep c).cl=c := (surjective c).choose_spec

/-- Two representatives of the same ideal class differ by a unit and a cube
in the fraction field. -/
theorem same_class (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (a b : Representative R) (h : a.cl=b.cl) :
    ∃ (u : Rˣ) (v : F), algebraMap R F a.gen =
      algebraMap R F (u:R)*algebraMap R F b.gen*v^3 := by
  obtain ⟨x,y,hx,_,hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp (congrArg Subtype.val h)
  have hc := congrArg (fun I : Ideal R ↦ I^3) hxy
  simp only [mul_pow,Ideal.span_singleton_pow,a.cube,b.cube,Ideal.span_singleton_mul_span_singleton] at hc
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hc.symm
  have hn : algebraMap R F x ≠ 0 := by
    intro e; exact hx ((IsFractionRing.injective R F) (e.trans (map_zero _).symm))
  refine ⟨u,algebraMap R F y/algebraMap R F x,?_⟩
  have H := congrArg (algebraMap R F) hu
  simp only [map_mul,map_pow] at H
  field_simp
  linear_combination -H

def identity : Representative R := ⟨1,1,by simp⟩

theorem class_identity : (identity (R:=R)).cl=1 := Subtype.ext (map_one _)

def product (a b : Representative R) : Representative R :=
  ⟨a.ideal*b.ideal,a.gen*b.gen,by
    change ((a.ideal:Ideal R)*(b.ideal:Ideal R))^3=_
    rw [mul_pow,a.cube,b.cube,Ideal.span_singleton_mul_span_singleton]⟩

theorem class_product (a b : Representative R) : (product a b).cl=a.cl*b.cl :=
  Subtype.ext (map_mul _ _ _)

private theorem cube_inj {I J : Ideal R} (hi : I≠0) (hj : J≠0) (h : I^3=J^3) : I=J := by
  classical
  apply associated_iff_eq.mp (associated_of_factorization_eq _ _ hi hj ?_)
  ext P
  have H := congrArg (fun L : Ideal R ↦ factorization L P) h
  simp only [factorization_pow,Finsupp.smul_apply,nsmul_eq_mul] at H
  omega

/-- The integral unit and field cube ambiguity detects equality of ideal classes exactly. -/
theorem class_iff (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    (a b : Representative R) : a.cl=b.cl ↔
    ∃ (u : Rˣ) (v : F), algebraMap R F a.gen=algebraMap R F (u:R)*algebraMap R F b.gen*v^3 := by
  refine ⟨same_class F a b,?_⟩
  rintro ⟨u,v,h⟩
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective R v
  have hy' : y≠0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
  have hyF : algebraMap R F y≠0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  have hx : x≠0 := by
    rintro rfl
    simp only [map_zero,zero_div,zero_pow (by decide : 3≠0),mul_zero] at h
    exact a.ne_zero ((IsFractionRing.injective R F) (h.trans (map_zero _).symm))
  have e : y^3*a.gen=(x^3*b.gen)*(u:R) := by
    apply IsFractionRing.injective R F
    simp only [map_mul,map_pow]
    field_simp at h
    linear_combination h
  apply Subtype.ext
  apply ClassGroup.mk0_eq_mk0_iff.mpr
  refine ⟨y,x,hy',hx,cube_inj ?_ ?_ ?_⟩
  · exact mul_ne_zero (by simpa using hy') (mem_nonZeroDivisors_iff_ne_zero.mp a.ideal.prop)
  · exact mul_ne_zero (by simpa using hx) (mem_nonZeroDivisors_iff_ne_zero.mp b.ideal.prop)
  simp only [mul_pow,Ideal.span_singleton_pow,a.cube,b.cube,Ideal.span_singleton_mul_span_singleton]
  exact Ideal.span_singleton_eq_span_singleton.mpr ⟨u⁻¹,by rw [e]; simp⟩

end
end BSDCubicIdealClasses

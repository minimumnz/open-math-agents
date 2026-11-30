import BSDMordellClass61
import BSDMordellHalfCube

/-! The Kummer class on the positive side of the descent at p = 61 vanishes. -/
namespace BSDMordellReal61
open BSDMordellHalfOrder BSDMordellClass61 BSDMordellCubicObstructions BSDMordellUnits61
private def f : BSDMordellUnits61.A →+* Qsqrtd 61 := ZOnePlusSqrtdOverTwo.toQsqrtdHom 15
private theorem fg : f g=⟨39/2,5/2⟩ := by ext <;> norm_num [f,g,ZOnePlusSqrtdOverTwo.toQsqrtdHom,ZOnePlusSqrtdOverTwo.toQsqrtdFun]
private theorem fg' : f g'=⟨39/2,(-5)/2⟩ := by ext <;> norm_num [f,g',ZOnePlusSqrtdOverTwo.toQsqrtdHom,ZOnePlusSqrtdOverTwo.toQsqrtdFun]
private theorem mapped (n t : ℤ) :
    f (basisEquiv 15 (numerator 15 n t))=⟨(n:ℚ),61*(t:ℚ)^3⟩ := by
  have h := @QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zOnePlusSqrtOverTwo_of_eq_apply 15 sf neone (numerator 15 n t)
  exact h.trans (numerator_coe 15 n t)

theorem cube : BSDMordellCubicLift.CubeCondition (61^3) := by
  intro x y pt
  obtain ⟨t,ht,hy,v,h|h|h⟩ := real_classes (show y^2=x^3+(D 15:ℚ)^3 from pt)
  · apply BSDMordellHalfCube.of_cube (d:=61) (by decide) ht hy (f v)
    have he := (mapped y.num t).symm.trans (congrArg f h)
    simpa only [map_pow,Int.cast_natCast] using he
  · have he := (mapped y.num t).symm.trans (congrArg f h)
    simp only [map_mul,fg,map_pow,Int.cast_natCast] at he
    have e := BSDMordellHalfCube.of_multiple (A:=39) (C:=5) (H:=2) (by exact_mod_cast ht.ne') (by decide) _ he
    apply (real_61 (-(f v).re/t) ((f v).im/t) ?_).elim
    unfold coeff at *
    linear_combination e
  · have he := (mapped y.num t).symm.trans (congrArg f h)
    simp only [map_mul,fg',map_pow,Int.cast_natCast] at he
    have e := BSDMordellHalfCube.of_multiple (A:=39) (C:=-5) (H:=2) (by exact_mod_cast ht.ne') (by decide) _ he
    exact (real_61 _ _ e).elim

end BSDMordellReal61

import BSDMordellConjugateFactors
import BSDMordellDescentClasses

/-! Three-descent in the ordinary quadratic order. The imaginary quadratic
field of discriminant −148 gives one full half of the descent for b = (−37)³. -/
namespace BSDMordellOrdinaryDescent
open QuadraticNumberFields BSDMordellCubicIdeals BSDMordellConjugateFactors BSDMordellCubicLift
open scoped NumberField

private theorem omega_coord (d : ℤ) (a b : ℤ) :
    (a:QuadraticNumberFields.Zsqrtd d)+b*(⟨0,1⟩ : QuadraticNumberFields.Zsqrtd d)=⟨a,b⟩ := by
  ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

private theorem star_omega (d : ℤ) : star (⟨0,1⟩ : QuadraticNumberFields.Zsqrtd d)= -(⟨0,1⟩ : QuadraticNumberFields.Zsqrtd d) := by
  ext <;> simp

private theorem square_omega (d : ℤ) : (⟨0,1⟩ : QuadraticNumberFields.Zsqrtd d)^2=d := by
  ext <;> simp [pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

theorem integral_unit_cube (d : ℤ) [Fact (Squarefree d)] [Fact (d≠1)] (h4 : d%4≠1)
    (hc : Nat.Coprime 3 (NumberField.classNumber (Qsqrtd (d:ℚ)))) {x y : ℚ}
    (hd : d≠0) (pt : y^2=x^3+(d:ℚ)^3) :
    ∃ (t : ℕ) (U : (QuadraticNumberFields.Zsqrtd d)ˣ) (V : QuadraticNumberFields.Zsqrtd d),
      0<t ∧ y.den=t^3 ∧ (⟨y.num,d*(t:ℤ)^3⟩ : QuadraticNumberFields.Zsqrtd d)=↑U*V^3 := by
  let S := 𝓞 (Qsqrtd (d:ℚ))
  let A := QuadraticNumberFields.Zsqrtd d
  let e : S ≃+* A := QuadraticNumberFields.RingOfIntegers.ringOfIntegers_equiv_zsqrtd_of_mod_four_ne_one d h4
  let w : A := ⟨0,1⟩
  let ω := e.symm w
  let f := (e.trans (starRingAut (R:=A))).trans e.symm
  obtain ⟨t,ht,hx,hy,hcop⟩ := denominators (b:=d^3) (by simpa using pt)
  let z := (y.num:S)+(d:S)*(t:S)^3*ω
  have ei (n : ℤ) : e (n:S)=(n:A) := map_intCast e n
  have en (n : ℕ) : e (n:S)=(n:A) := map_natCast e n
  have fi (n : ℤ) : f (n:S)=(n:S) := map_intCast f n
  have fn (n : ℕ) : f (n:S)=(n:S) := map_natCast f n
  have ez : e z=⟨y.num,d*(t:ℤ)^3⟩ := by
    simp only [z,ω,map_add,map_mul,ei,map_pow,en,e.apply_symm_apply]
    rw [←omega_coord d y.num (d*(t:ℤ)^3)]
    push_cast
    rfl
  have hn : y.num^2=x.num^3+d^3*(t:ℤ)^6 := by
    have hxn := Rat.mul_den_eq_num x
    have hyn := Rat.mul_den_eq_num y
    rw [hx] at hxn
    rw [hy] at hyn
    apply Int.cast_injective (α:=ℚ)
    push_cast at hxn hyn ⊢
    rw [←hxn,←hyn]
    linear_combination (t:ℚ)^6*pt
  have cw : f ω= -ω := by
    apply e.injective
    change e (e.symm (star (e (e.symm w))))=e (-e.symm w)
    simp only [e.apply_symm_apply,map_neg]
    exact star_omega d
  have hs : ω^2=(d:S) := by
    apply e.injective; simp only [ω,map_pow,ei,e.apply_symm_apply]
    exact square_omega d
  have zn : z≠0 := by
    intro h
    have h' := congrArg QuadraticAlgebra.im (ez.symm.trans ((congrArg e h).trans (map_zero e)))
    change d*(t:ℤ)^3=0 at h'
    exact (mul_ne_zero hd (pow_ne_zero _ (by exact_mod_cast ht.ne'))) h'
  have hnorm : z*f z=(x.num:S)^3 := by
    simp only [z,map_add,fi,map_mul,map_pow,fn,cw]
    have HH : (y.num:S)^2=(x.num:S)^3+(d:S)^3*(t:S)^6 := by simpa using congrArg (Int.castRingHom S) hn
    linear_combination HH - (d:S)^2*(t:S)^6*hs
  have hb (s : S) : ∃ a b : ℤ, s=(a:S)+b*ω := by
    refine ⟨(e s).re,(e s).im,e.injective ?_⟩
    simp only [map_add,ei,map_mul,ω,e.apply_symm_apply]
    rw [omega_coord]
  have cop : IsCoprime y.num (t:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  obtain ⟨I,hI⟩ := ordinary_span_cube (m:=x.num) f hb hs cw cop z zn rfl hnorm
  obtain ⟨u,v,hv⟩ := unit_times_cube hc hI
  refine ⟨t,Units.map e.toMonoidHom u,e v,ht,hy,?_⟩
  rw [←ez,hv,map_mul,map_pow]; rfl

/-- A cube in the ordinary integral quadratic order yields the two rational
coordinate identities for the dual isogeny. -/
theorem of_integral_cube {d : ℤ} (hd : d≠0) {y : ℚ} {t : ℕ} (ht : 0<t)
    (hy : y.den=t^3) (v : QuadraticNumberFields.Zsqrtd d)
    (eqn : (⟨y.num,d*(t:ℤ)^3⟩ : QuadraticNumberFields.Zsqrtd d)=v^3) :
    ∃ U V : ℚ, y=U^3+3*(d:ℚ)^3*U*V^2 ∧ 1=3*U^2*V+(d:ℚ)^3*V^3 := by
  have h1 := congrArg QuadraticAlgebra.re eqn
  have h2 := congrArg QuadraticAlgebra.im eqn
  simp [pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] at h1 h2
  have yn := Rat.mul_den_eq_num y
  rw [hy] at yn
  push_cast at yn
  obtain ⟨a,b⟩ := v
  have rt : (t:ℚ)≠0 := by exact_mod_cast ht.ne'
  have rd : (d:ℚ)≠0 := by exact_mod_cast hd
  refine ⟨(a:ℚ)/t,(b:ℚ)/((d:ℚ)*t),?_,?_⟩
  · have hh : (y.num:ℚ)=(a:ℚ)^3+3*(d:ℚ)*a*(b:ℚ)^2 := by
      exact_mod_cast (show y.num=a^3+3*d*a*b^2 by dsimp at h1; linarith only [h1])
    field_simp [rt,rd]; linear_combination (yn.trans hh)
  · have hh : (d:ℚ)*(t:ℚ)^3=3*(a:ℚ)^2*b+(d:ℚ)*(b:ℚ)^3 := by
      exact_mod_cast (show d*(t:ℤ)^3=3*a^2*b+d*b^3 by dsimp at h2; linarith only [h2])
    field_simp [rt,rd]; linear_combination hh

theorem neg37_cube : CubeCondition ((-37:ℚ)^3) := by
  intro x y pt
  have hc : Nat.Coprime 3 (NumberField.classNumber (Qsqrtd ((-37:ℤ):ℚ))) := by
    rw [BSDMordellDescentClasses.classNumber_neg37]; decide
  obtain ⟨t,u,v,ht,hy,he⟩ := integral_unit_cube (-37) (by decide) hc (by decide) pt
  rcases (QuadraticNumberFields.Units.isUnit_zsqrtd_iff_of_lt_neg_one (by decide : (-37:ℤ)< -1) u).mp u.isUnit with h|h
  · apply of_integral_cube (d:=-37) (by decide) ht hy v
    simpa [h] using he
  · apply of_integral_cube (d:=-37) (by decide) ht hy (-v)
    rw [show (-v)^3= -(v^3) by ring]
    simpa [h] using he

end BSDMordellOrdinaryDescent

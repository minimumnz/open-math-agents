import BSDMordellHalfOrder

/-! Two rational coordinate tests in a quadratic field for three-isogeny descent. -/
namespace BSDMordellHalfCube
open BSDMordellCubicObstructions
variable {d : ℚ}

theorem of_cube (hd : d≠0) {y : ℚ} {t : ℕ} (ht : 0<t) (hy : y.den=t^3)
    (v : Qsqrtd d) (h : (⟨(y.num:ℚ),d*(t:ℚ)^3⟩ : Qsqrtd d)=v^3) :
    ∃ U V : ℚ, y=U^3+3*d^3*U*V^2 ∧ 1=3*U^2*V+d^3*V^3 := by
  have er := congrArg QuadraticAlgebra.re h
  have ei := congrArg QuadraticAlgebra.im h
  have yn := Rat.mul_den_eq_num y
  rw [hy] at yn
  push_cast at yn
  obtain ⟨a,b⟩ := v
  simp [pow_succ] at er ei
  have rt : (t:ℚ)≠0 := by exact_mod_cast ht.ne'
  refine ⟨a/t,b/(d*t),?_,?_⟩
  · field_simp [rt,hd]; linear_combination yn+er
  · field_simp [rt,hd]; linear_combination ei

theorem of_multiple {n t A C H : ℚ} (ht : t≠0) (hH : H≠0)
    (v : Qsqrtd d) (h : (⟨n,d*t^3⟩ : Qsqrtd d)=(⟨A/H,C/H⟩ : Qsqrtd d)*v^3) :
    coeff d A C (v.re/t) (v.im/t)=H*d := by
  obtain ⟨a,b⟩ := v
  have ei := congrArg QuadraticAlgebra.im h
  simp [pow_succ] at ei
  unfold coeff; dsimp
  field_simp [ht,hH] at ei ⊢
  linarith only [ei]

end BSDMordellHalfCube

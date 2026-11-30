import BSDMordellCubicLift

/-! Exact membership in the image of the rational dual three-isogeny. -/
namespace BSDMordellDescentImage
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellThreeChord BSDMordellThreeIsogeny BSDMordellCubicLift
noncomputable section

def IsCubeAt (b y : ℚ) : Prop :=
  ∃ u v : ℚ, y=u^3+3*b*u*v^2 ∧ 1=3*u^2*v+b*v^3

private theorem coord_from_lift {b x y : ℚ} (hp : y^2=x^3+(-27*b)) (hx : x≠0) :
    IsCubeAt b (Y (-27*b) x y/27) := by
  refine ⟨y/(3*x),3/x,?_,?_⟩
  · unfold Y; field_simp [hx]; linear_combination -27*y*hp
  · field_simp [hx]; linear_combination -hp

theorem some_mem_iff {b x y : ℚ} (hb : b≠0) (p : (curve b).toAffine.Nonsingular x y) :
    (.some x y p : (curve b).toAffine.Point)∈(dualHom b hb).range ↔ IsCubeAt b y := by
  let B := -27*b
  let C := -27*B
  have := elliptic (b:=B) (mul_ne_zero (by norm_num) hb)
  have := elliptic (b:=C) (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hb))
  let e := tripleScale b hb
  obtain ⟨q,hq⟩ := scale_some (u:=(3:ℚ)) (b:=b) (c:=C) (by norm_num) (by dsimp [B,C]; ring) p
  constructor
  · rintro ⟨Q,hQ⟩
    have he := congrArg e hQ
    change e (e.symm (phi B Q))=e (.some x y p) at he
    rw [e.apply_symm_apply,show e (.some x y p)=_ from hq] at he
    cases Q with
    | zero => cases he
    | some X Y P =>
      by_cases hx : X=0
      · rw [phi,dif_pos hx] at he; cases he
      rw [phi,dif_neg hx,Point.mk,Point.some.injEq] at he
      have hy : y=BSDMordellThreeChord.Y B X Y/27 := by linarith only [he.2]
      rw [hy]; exact coord_from_lift (equation.mp P.1) hx
  · rintro ⟨u,v,hy,hv⟩
    obtain ⟨hn,hE,hX,hY⟩ := lift_coordinates (equation.mp p.1) hy hv
    have hp : (curve B).toAffine.Equation (3/v) (9*u/v) := by
      rw [equation]; dsimp [B]; linarith only [hE]
    refine ⟨Point.mk hp,e.injective ?_⟩
    change e (e.symm (phi B (.some (3/v) (9*u/v) (Affine.equation_iff_nonsingular.mp hp))))=e (.some x y p)
    rw [e.apply_symm_apply,show e (.some x y p)=_ from hq]
    rw [phi,dif_neg (div_ne_zero (by norm_num) hn),Point.mk,Point.some.injEq]
    exact ⟨by norm_num; exact hX,by norm_num; exact hY⟩

theorem surjective_iff {b : ℚ} (hb : b≠0) :
    Function.Surjective (dualHom b hb) ↔ CubeCondition b := by
  refine ⟨?_,surjective_dual hb⟩
  intro surj x y hp
  have := elliptic hb
  have p := Affine.equation_iff_nonsingular.mp (equation.mpr hp)
  exact (some_mem_iff hb p).mp (surj (.some x y p))

end
end BSDMordellDescentImage

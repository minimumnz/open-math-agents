import BSDMordellThreeIsogeny

/-! An explicit rational lift through the dual three-isogeny. The two
coefficient equations express that y + √b is the cube of u + v√b. -/
namespace BSDMordellCubicLift
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellThreeChord BSDMordellThreeIsogeny
noncomputable section

def CubeCondition (b : ℚ) : Prop :=
  ∀ x y : ℚ, y^2=x^3+b → ∃ u v : ℚ, y=u^3+3*b*u*v^2 ∧ 1=3*u^2*v+b*v^3

theorem lift_coordinates {b x y u v : ℚ} (hp : y^2=x^3+b)
    (hy : y=u^3+3*b*u*v^2) (hv : 1=3*u^2*v+b*v^3) :
    v≠0 ∧ (9*u/v)^2=(3/v)^3-27*b ∧
      X (-27*b) (3/v)=9*x ∧ Y (-27*b) (3/v) (9*u/v)=27*y := by
  have hn : v≠0 := by rintro rfl; norm_num at hv
  have hc : x^3=(u^2-b*v^2)^3 := by
    calc x^3 = y^2-b*1^2 := by linarith only [hp]
         _ = _ := by nth_rw 1 [hy]; rw [hv]; ring
  have hx : x=u^2-b*v^2 := (Odd.strictMono_pow (by decide : Odd 3)).injective hc
  refine ⟨hn,?_,?_,?_⟩
  · field_simp [hn]; linear_combination -27*hv
  · rw [hx]; unfold X; field_simp [hn]; linear_combination 27*hv
  · rw [hy]; unfold Y; field_simp [hn]; linear_combination 243*u*hv

def tripleScale (b : ℚ) (hb : b≠0) :
    (curve b).toAffine.Point ≃+ (curve (-27*(-27*b))).toAffine.Point := by
  have := elliptic (b:= -27*(-27*b)) (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hb))
  exact scale (u:=(3:ℚ)) (by norm_num) (by ring)

def dualHom (b : ℚ) (hb : b≠0) :
    (curve (-27*b)).toAffine.Point →+ (curve b).toAffine.Point := by
  have hB : -27*b≠0 := mul_ne_zero (by norm_num) hb
  have := elliptic (b:= -27*(-27*b)) (mul_ne_zero (by norm_num) hB)
  exact (tripleScale b hb).symm.toAddMonoidHom.comp (hom _ hB)

theorem surjective_dual {b : ℚ} (hb : b≠0) (H : CubeCondition b) :
    Function.Surjective (dualHom b hb) := by
  let B := -27*b
  let C := -27*B
  have hB : B≠0 := mul_ne_zero (by norm_num) hb
  have hC : C≠0 := mul_ne_zero (by norm_num) hB
  have := elliptic hB
  have := elliptic hC
  let e := scale (u:=(3:ℚ)) (b:=b) (c:=C) (by norm_num) (by dsimp [C,B]; ring)
  intro P
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y p =>
    obtain ⟨u,v,hy,hv⟩ := H x y (equation.mp p.1)
    obtain ⟨hn,he,hx',hy'⟩ := lift_coordinates (equation.mp p.1) hy hv
    have hpoint : (curve B).toAffine.Equation (3/v) (9*u/v) := by
      rw [equation]; dsimp [B]; linarith only [he]
    obtain ⟨pq,hq⟩ := scale_some (u:=(3:ℚ)) (b:=b) (c:=C) (by norm_num) (by dsimp [B,C]; ring) p
    refine ⟨Point.mk hpoint,?_⟩
    apply e.injective
    change e (e.symm (phi B (.some (3/v) (9*u/v) (Affine.equation_iff_nonsingular.mp hpoint))))=e (.some x y p)
    rw [e.apply_symm_apply]
    rw [phi,dif_neg (div_ne_zero (by norm_num) hn),show e (.some x y p)=_ from hq,Point.mk,Point.some.injEq]
    exact ⟨by norm_num; exact hx',by norm_num; exact hy'⟩

end
end BSDMordellCubicLift

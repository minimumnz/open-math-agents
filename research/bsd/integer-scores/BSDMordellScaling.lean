import BSDRankZeroIsogenyClass

/-! Scaling and rational base change on the points of a Mordell curve. -/
namespace BSDMordellScaling
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section

def curve {R : Type*} [Ring R] (b : R) : WeierstrassCurve R := ⟨0,0,0,0,b⟩

theorem equation {K : Type*} [Field K] {b x y : K} :
    (curve b).toAffine.Equation x y ↔ y^2=x^3+b := by
  simp [Affine.equation_iff,curve]

theorem elliptic {K : Type*} [Field K] [CharZero K] {b : K} (hb : b≠0) : (curve b).IsElliptic := by
  rw [isElliptic_iff,isUnit_iff_ne_zero]
  have h : (curve b).Δ = -432*b^2 := by simp [curve,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]; ring
  rw [h]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)

private def castEquiv {K : Type*} [Field K] [DecidableEq K] {E F : WeierstrassCurve K} (h : E=F) :
    E.toAffine.Point ≃+ F.toAffine.Point := by cases h; exact AddEquiv.refl _

private theorem cast_some {K : Type*} [Field K] [DecidableEq K] {E F : WeierstrassCurve K} (h : E=F)
    {x y : K} (hp : E.toAffine.Nonsingular x y) :
    castEquiv h (.some x y hp)=.some x y (h ▸ hp) := by cases h; rfl

def dilation {K : Type*} [Field K] (u : K) (hu : u≠0) : VariableChange K := ⟨Units.mk0 u hu,0,0,0⟩

theorem dilation_curve {K : Type*} [Field K] {b c u : K} (hu : u≠0) (hc : c=u^6*b) :
    dilation u hu • curve c=curve b := by
  ext <;> simp [dilation,curve,variableChange_a₁,variableChange_a₂,variableChange_a₃,
    variableChange_a₄,variableChange_a₆,hc,hu]

def scale {K : Type*} [Field K] [DecidableEq K] {b c u : K} [(curve c).IsElliptic]
    (hu : u≠0) (hc : c=u^6*b) : (curve b).toAffine.Point ≃+ (curve c).toAffine.Point :=
  (castEquiv (dilation_curve hu hc).symm).trans (Point.equivVariableChange _ _)

theorem scale_some {K : Type*} [Field K] [DecidableEq K] {b c u : K} [(curve c).IsElliptic]
    (hu : u≠0) (hc : c=u^6*b) {x y : K} (hp : (curve b).toAffine.Nonsingular x y) :
    ∃ h, scale hu hc (.some x y hp)=.some (u^2*x) (u^3*y) h := by
  simp only [scale,AddEquiv.trans_apply,cast_some,Point.equivVariableChange_some]
  simp [dilation]
  rw [←Affine.equation_iff_nonsingular,equation]
  have h := equation.mp hp.1
  rw [mul_pow,h,hc]; ring

theorem map_curve {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (b : R) :
    (curve b).map f=curve (f b) := by ext <;> simp [curve]

def embed (b : ℚ) : (curve b).toAffine.Point →+ (curve (b:ℂ)).toAffine.Point :=
  ((castEquiv (show (curve b).baseChange ℂ=curve (b:ℂ) from map_curve _ b)).toAddMonoidHom).comp
    ((Point.baseChange (W':=(curve b).toAffine) ℚ ℂ).comp
      (castEquiv (show (curve b).baseChange ℚ=curve b by exact (map_curve _ b).trans (by simp))).symm.toAddMonoidHom)

theorem embed_injective (b : ℚ) : Function.Injective (embed b) :=
  (castEquiv _).injective.comp ((Point.map_injective (Algebra.ofId ℚ ℂ)).comp (castEquiv _).symm.injective)

theorem embed_some (b x y : ℚ) (hb : b≠0) (hp : (curve b).toAffine.Nonsingular x y) :
    ∃ h, embed b (.some x y hp)=.some (x:ℂ) (y:ℂ) h := by
  unfold embed
  simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom]
  have he : ∀ {E F : WeierstrassCurve ℚ} (h : E=F) {x y : ℚ} (p : F.toAffine.Nonsingular x y),
      (castEquiv h).symm (.some x y p)=.some x y (h.symm ▸ p) := by intro E F h; cases h; intros; rfl
  simp only [he,Point.baseChange,Point.map_some,cast_some]
  have := elliptic (b:=(b:ℂ)) (by exact_mod_cast hb)
  refine ⟨?_,rfl⟩
  rw [←Affine.equation_iff_nonsingular,equation]
  exact_mod_cast (equation.mp hp.1)

end
end BSDMordellScaling

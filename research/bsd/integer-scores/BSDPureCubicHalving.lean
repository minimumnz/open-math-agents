import BSDPureCubicField
import BSDMordellTripling

/-! An explicit rational half of a point on y²=x³+16D³ from a square
root of x+2D∛2. -/
namespace BSDPureCubicHalving
open BSDPureCubicField BSDMordellScaling WeierstrassCurve WeierstrassCurve.Affine
noncomputable section

private theorem double_point {b x y t u : ℚ} (hb : b≠0) (h : (curve b).toAffine.Nonsingular x y)
    (h1 : t^2-2*u=3*x) (h2 : u^2+2*t*y=3*x^2) :
    ∃ Q : (curve b).toAffine.Point, 2 • Q=.some x y h := by
  have := elliptic hb
  let X := x+u
  let Y := -y-t*u
  have eq := equation.mp h.1
  have hQ : Y^2=X^3+b := by
    dsimp [X,Y]; linear_combination eq + u^2*h1 + u*h2
  have tangent : 2*Y*(-t)=3*X^2 := by
    dsimp [X,Y]; linear_combination 2*u*h1 + h2
  have hy : Y≠0 := by
    intro e
    rw [e] at tangent hQ
    have hx : X=0 := by nlinarith [sq_nonneg X]
    exact hb (by simpa [hx] using hQ.symm)
  have pr : (curve b).toAffine.Nonsingular X Y := equation_iff_nonsingular.mp (equation.mpr hQ)
  refine ⟨.some X Y pr,?_⟩
  have hn : Y≠(curve b).toAffine.negY X Y := by
    simp [curve,Affine.negY]; intro e; exact hy (by linarith)
  have hm : (curve b).toAffine.slope X X Y Y= -t := by
    rw [slope_of_Y_ne rfl hn]; simp [curve,Affine.negY]; field_simp [hy]; linear_combination -tangent
  have hx : (-t)^2-X-X=x := by dsimp [X]; linear_combination h1
  rw [two_nsmul,Point.add_some (fun H ↦ hn H.2),Point.some.injEq,hm]
  constructor
  · simpa [Affine.addX,curve] using hx
  · simp [Affine.addY,Affine.negAddY,Affine.negY,Affine.addX,curve] at *
    dsimp [X,Y] at *; linear_combination t*h1

theorem half {D x y : ℚ} (hD : D≠0) (h : (curve (16*D^3)).toAffine.Nonsingular x y)
    (hs : ∃ v : K, v^2=elt x (2*D) 0) :
    ∃ Q : (curve (16*D^3)).toAffine.Point, 2 • Q=.some x y h := by
  obtain ⟨v,hv⟩ := hs
  have eq := equation.mp h.1
  have H := congrArg (Algebra.norm ℚ) hv
  rw [map_pow,norm] at H
  have hn : (Algebra.norm ℚ v)^2=y^2 := by rw [H,eq]; unfold normForm; ring
  have hneg : Algebra.norm ℚ (-1:K)= -1 := by
    rw [show (-1:K)=elt (-1) 0 0 by simp [elt],norm]; norm_num [normForm]
  obtain ⟨v,hv,hy⟩ : ∃ w : K, w^2=elt x (2*D) 0 ∧ Algebra.norm ℚ w= -y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hn with e|e
    · refine ⟨-v,by simpa using hv,?_⟩
      rw [←neg_one_mul v,map_mul,hneg,e,neg_one_mul]
    · exact ⟨v,hv,e⟩
  obtain ⟨a,b,c,rfl⟩ := coords v
  rw [norm] at hy
  rw [pow_two,mul_elt] at hv
  obtain ⟨e1,e2,e3⟩ := injective hv
  apply double_point (by exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hD)) h (t:=3*a) (u:=3*a^2-6*b*c)
  · linear_combination 3*e1
  · rw [←neg_eq_iff_eq_neg.mpr hy,←e1]; unfold normForm
    linear_combination -6*(2*a*b+2*c^2)*e3

end
end BSDPureCubicHalving

import BSDRankZeroIsogenyClass

/-! Rational two-division on any smooth short Weierstrass equation,
including curves and points with rational two-torsion. -/
namespace BSDShortTwoDivision
open BSDRankZeroIsogenyClass WeierstrassCurve WeierstrassCurve.Affine
noncomputable section

theorem equation {a b x y : ℚ} : (short a b).Equation x y ↔ y^2=x^3+a*x+b := by
  simp [Affine.equation_iff,short]

theorem double_point {a b x y t u : ℚ} [(short a b).IsElliptic]
    (h : (short a b).Nonsingular x y)
    (h1 : t^2-2*u=3*x) (h2 : u^2+2*t*y=3*x^2+a) :
    ∃ Q : (short a b).Point, 2 • Q=.some x y h := by
  let X := x+u
  let Y := -y-t*u
  have eq := equation.mp h.1
  have hQ : Y^2=X^3+a*X+b := by dsimp [X,Y]; linear_combination eq + u^2*h1 + u*h2
  have tangent : 2*Y*(-t)=3*X^2+a := by dsimp [X,Y]; linear_combination 2*u*h1 + h2
  have pr : (short a b).Nonsingular X Y := equation_iff_nonsingular.mp (equation.mpr hQ)
  have hy : Y≠0 := by
    intro e
    have nz := ((short a b).nonsingular_iff X Y).mp pr
    rcases nz.2 with H|H <;> simp [short,e] at H
    exact H (by simpa [e] using tangent)
  refine ⟨.some X Y pr,?_⟩
  have hn' : Y≠(short a b).negY X Y := by
    simp [short,Affine.negY]; intro e; exact hy (by linarith)
  have hm : (short a b).slope X X Y Y= -t := by
    rw [slope_of_Y_ne rfl hn']; simp [short,Affine.negY]; field_simp [hy]; linear_combination -tangent
  have hx : (-t)^2-X-X=x := by dsimp [X]; linear_combination h1
  rw [two_nsmul,Point.add_some (fun H ↦ hn' H.2),Point.some.injEq,hm]
  constructor
  · simpa [Affine.addX,short] using hx
  · simp [Affine.addY,Affine.negAddY,Affine.negY,Affine.addX,short] at *
    dsimp [X,Y] at *; linear_combination t*h1

def quartic (a x y t : ℚ) := t^4-6*x*t^2+8*y*t-3*x^2-4*a

theorem half_iff {a b x y : ℚ} [(short a b).IsElliptic] (h : (short a b).Nonsingular x y) :
    (∃ Q : (short a b).Point, 2 • Q=.some x y h) ↔ ∃ t : ℚ, quartic a x y t=0 := by
  constructor
  · rintro ⟨Q,H⟩
    cases Q with
    | zero => change 2 • (0:(short a b).Point)=_ at H; rw [nsmul_zero] at H; cases H
    | some X Y q =>
      rw [two_nsmul] at H
      by_cases hn : Y=(short a b).negY X Y
      · rw [Point.add_of_Y_eq rfl hn] at H; cases H
      let m := (short a b).slope X X Y Y
      have hy : Y≠0 := by rintro rfl; exact hn (by simp [short,Affine.negY])
      have hm : 2*Y*m=3*X^2+a := by
        dsimp [m]; rw [slope_of_Y_ne rfl hn]; simp [short,Affine.negY]; field_simp [hy]; ring
      rw [Point.add_some (fun he ↦ hn he.2),Point.some.injEq] at H
      have hx : x=m^2-2*X := by
        calc x = (short a b).addX X X m := H.1.symm
             _ = _ := by simp [Affine.addX,short]; ring
      have hy' : y=m*(X-x)-Y := by
        calc y = (short a b).addY X X Y m := H.2.symm
             _ = _ := by rw [←H.1]; simp [m,Affine.addY,Affine.negAddY,Affine.negY,short]; ring
      refine ⟨-m,?_⟩
      rw [quartic,hy',hx]; linear_combination 4*hm
  · rintro ⟨t,ht⟩
    apply double_point h (t:=t) (u:=(t^2-3*x)/2)
    · ring
    · unfold quartic at ht; linear_combination ht/4

/-- Coefficients of a square in ℚ[T]/(T³+aT+b), computed in the power basis. -/
def SquareAt (a b x : ℚ) := ∃ r s t : ℚ, r^2-2*b*s*t=x ∧
  2*r*s-2*a*s*t-b*t^2= -1 ∧ s^2+2*r*t-a*t^2=0

private def tr (a r t : ℚ) := 3*r-2*a*t
private def second (a b r s t : ℚ) := 3*r^2-4*a*r*t+a*s^2+3*b*s*t+a^2*t^2
private def norm (a b r s t : ℚ) := r^3-2*a*r^2*t+a*r*s^2+3*b*r*s*t+a^2*r*t^2-b*s^3-a*b*s*t^2+b^2*t^3

theorem square_iff {a b x y : ℚ} [(short a b).IsElliptic] (h : (short a b).Nonsingular x y) :
    SquareAt a b x ↔ ∃ Q : (short a b).Point, 2 • Q=.some x y h := by
  constructor
  · rintro ⟨r,s,t,hA,hB,hC⟩
    let T := tr a r t
    let U := second a b r s t
    let N := norm a b r s t
    have one : T^2-2*U=3*x := by
      dsimp [T,U,tr,second]; linear_combination 3*hA-2*a*hC
    have two : U^2-2*T*N=3*x^2+a := by
      calc _ = second a b (r^2-2*b*s*t) (2*r*s-2*a*s*t-b*t^2) (s^2+2*r*t-a*t^2) := by dsimp [T,U,N,tr,second,norm]; ring
           _ = _ := by rw [hA,hB,hC]; unfold second; ring
    have eq : N^2=y^2 := by
      calc _ = norm a b (r^2-2*b*s*t) (2*r*s-2*a*s*t-b*t^2) (s^2+2*r*t-a*t^2) := by dsimp [N,norm]; ring
           _ = _ := by rw [hA,hB,hC,equation.mp h.1]; unfold norm; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with he|he
    · apply double_point h (t:=-T) (u:=U)
      · linear_combination one
      · rw [←he]; linear_combination two
    · apply double_point h one; rw [he] at two; linear_combination two
  · intro hd
    obtain ⟨t,ht⟩ := (half_iff h).mp hd
    let u := (t^2-3*x)/2
    let X := x+u
    let Y := -y-t*u
    have h1 : t^2-2*u=3*x := by dsimp [u]; ring
    have h2 : u^2+2*t*y=3*x^2+a := by dsimp [u]; unfold quartic at ht; linear_combination ht/4
    have hQ : Y^2=X^3+a*X+b := by dsimp [Y,X]; linear_combination equation.mp h.1 + u^2*h1 + u*h2
    have tangent : 2*Y*(-t)=3*X^2+a := by dsimp [Y,X]; linear_combination 2*u*h1+h2
    have pr : (short a b).Nonsingular X Y := equation_iff_nonsingular.mp (equation.mpr hQ)
    have hy : Y≠0 := by
      intro e
      rcases ((short a b).nonsingular_iff X Y).mp pr |>.2 with H|H <;> simp [short,e] at H
      exact H (by simpa [e] using tangent)
    refine ⟨(X^2+a)/Y+t,X/Y,1/Y,?_,?_,?_⟩
    · field_simp [hy]
      have hx : x=t^2-2*X := by dsimp [X]; linear_combination -h1
      rw [hx]
      linear_combination 2*X*hQ - (X^2+a)*tangent
    · field_simp [hy]; linear_combination hQ - X*tangent
    · field_simp [hy]; linear_combination -tangent

end
end BSDShortTwoDivision

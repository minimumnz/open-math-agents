import BSDShortHalvingTest

/-! Executable two-division on rational Weierstrass equations, in the input coordinates. -/
namespace BSDWeierstrassHalving
open WeierstrassCurve WeierstrassCurve.Affine BSDRankZeroIsogenyClass

def X (E : Affine ℚ) (x : ℚ) := x+E.b₂/12
def Y (E : Affine ℚ) (x y : ℚ) := y+(E.a₁*x+E.a₃)/2
def A (E : Affine ℚ) := -E.c₄/48

def test (E : Affine ℚ) : E.Point → Bool
  | .zero => true
  | .some x y _ => BSDShortHalvingTest.test (A E) (X E x) (Y E x y)

private def changeOf (E : Affine ℚ) : VariableChange ℚ :=
  ⟨1,-E.b₂/12,-E.a₁/2,E.a₁*E.b₂/24-E.a₃/2⟩

private theorem short_eq (E : Affine ℚ) :
    changeOf E • E=short (A E) (changeOf E • E).a₆ := by
  ext <;> simp [short,A,changeOf,variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,b₂,b₄,c₄] <;> ring

private theorem short_case (W : Affine ℚ) [W.IsElliptic] (a b : ℚ) (eq : W=short a b) {x y : ℚ}
    (h : W.Nonsingular x y) :
    BSDShortHalvingTest.test a x y=true ↔ ∃ Q : W.Point, 2 • Q=.some x y h := by
  subst W; exact BSDShortHalvingTest.test_iff h

theorem test_iff (E : Affine ℚ) [E.IsElliptic] (P : E.Point) :
    test E P=true ↔ ∃ Q : E.Point, 2 • Q=P := by
  cases P with
  | zero => exact ⟨fun _ ↦ ⟨0,nsmul_zero _⟩,fun _ ↦ rfl⟩
  | some x y h =>
    let C := changeOf E
    let u := X E x
    let v := Y E x y
    have hx : (C.u:ℚ)^2*u+C.r=x := by simp [C,changeOf,u,X]; ring
    have hy : (C.u:ℚ)^3*v+(C.u:ℚ)^2*C.s*u+C.t=y := by simp [C,changeOf,u,v,X,Y]; ring
    have hq : (C • E).toAffine.Nonsingular u v := by
      apply equation_iff_nonsingular.mp
      apply (variableChange_equation E C u v).mp
      simpa only [hx,hy] using h.1
    let e := Point.equivVariableChange E C
    have he : e (.some u v hq)=.some x y h := by
      change Point.equivVariableChange E C _=_
      rw [Point.equivVariableChange_some,Point.some.injEq]; exact ⟨hx,hy⟩
    change BSDShortHalvingTest.test (A E) u v=true ↔ _
    rw [short_case (C • E) _ _ (short_eq E) hq]
    constructor
    · rintro ⟨Q,hQ⟩; exact ⟨e Q,by rw [←map_nsmul,hQ,he]⟩
    · rintro ⟨Q,hQ⟩; refine ⟨e.symm Q,e.injective ?_⟩
      rw [map_nsmul,e.apply_symm_apply,hQ,he]

theorem same_coset (E : Affine ℚ) [E.IsElliptic] (P Q : E.Point) :
    test E (P-Q)=true ↔ (P : E.Point ⧸ (nsmulAddMonoidHom 2).range)=Q := by
  rw [test_iff,QuotientAddGroup.eq_iff_sub_mem]
  rfl

end BSDWeierstrassHalving

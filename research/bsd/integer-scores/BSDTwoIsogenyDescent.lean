import BSDTwoIsogenyRank

/-! Rank zero is invariant under a rational two-isogeny, via explicit finite fibers. -/

namespace BSDTwoIsogeny

/-- A rational curve with a marked rational point of order two at (0,0). -/
def marked (a b : ℚ) : WeierstrassCurve.Affine ℚ := ⟨0,a,0,b,0⟩

private theorem finite_iff_rank_zero (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic] :
    Finite W.Point ↔ Module.finrank ℤ W.Point=0 := by
  constructor
  · intro h; exact OMACM8.cm8Rn1_finrank_int_of_finite _
  · intro h
    let : Module.Finite ℤ W.Point :=
      Module.Finite.iff_addGroup_fg.mpr WeierstrassCurve.Affine.fg_point_of_numberField
    exact Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.mp h)

private def xvalue {W : WeierstrassCurve.Affine ℚ} : W.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

/-- If the target of the explicit degree-two map has finitely many points, so does
the source. A scale s is included to apply the same proof to the dual map. -/
private theorem finite_source (a b s A B : ℚ) (hs : s ≠ 0) (hA : s^2*A = -2*a)
    (hB : s^4*B=a^2-4*b) [(marked A B).IsElliptic] [Finite (marked A B).Point] :
    Finite (marked a b).Point := by
  classical
  let S : Set ℚ := insert 0 (⋃ X ∈ Set.range (@xvalue (marked A B)),
    {x : ℚ | x^2+(a-s^2*X)*x+b=0})
  have hS : S.Finite :=
    ((Set.finite_range (@xvalue (marked A B))).biUnion (fun X _ ↦ finite_quadratic _ _)).insert _
  let V : Set ℚ := ⋃ x ∈ S, {y : ℚ | y^2+0*y+(-(x^3+a*x^2+b*x))=0}
  have hV : V.Finite := hS.biUnion fun x _ ↦ finite_quadratic _ _
  apply OMACM8.cm8Rn1_finite_point_of_finite _ (hS.prod hV)
  intro x y h
  have hy : y^2 = x^3+a*x^2+b*x := by
    simpa [WeierstrassCurve.Affine.equation_iff,marked] using h.1
  have hxS : x ∈ S := by
    by_cases hx : x=0
    · exact Or.inl hx
    let X := (x^2+a*x+b)/(s^2*x)
    let Y := y*(x^2-b)/(s^3*x^2)
    have heq : (marked A B).Equation X Y := by
      simp only [WeierstrassCurve.Affine.equation_iff,marked,zero_mul,add_zero]
      have hA' : A = (-2*a)/s^2 := (eq_div_iff (pow_ne_zero _ hs)).mpr (by rwa [mul_comm])
      have hB' : B = (a^2-4*b)/s^4 := (eq_div_iff (pow_ne_zero _ hs)).mpr (by rwa [mul_comm])
      rw [hA',hB']
      dsimp [X,Y]
      field_simp [hs,hx]
      rw [hy]; ring
    have hX : X ∈ Set.range (@xvalue (marked A B)) :=
      ⟨WeierstrassCurve.Affine.Point.mk heq,rfl⟩
    apply Set.mem_insert_of_mem
    apply Set.mem_iUnion_of_mem X
    apply Set.mem_iUnion_of_mem hX
    change x^2+(a-s^2*X)*x+b=0
    dsimp [X]; field_simp [hs,hx]; ring
  refine ⟨hxS,Set.mem_iUnion_of_mem x (Set.mem_iUnion_of_mem hxS ?_)⟩
  change y^2+0*y+(-(x^3+a*x^2+b*x))=0
  rw [hy]; ring

/-- Both sides of a rational two-isogeny have rank zero together. -/
theorem two_isogeny_rank_zero_iff (a b : ℚ)
    [(marked a b).IsElliptic] [(marked (-2*a) (a^2-4*b)).IsElliptic] :
    Module.finrank ℤ (marked a b).Point=0 ↔
    Module.finrank ℤ (marked (-2*a) (a^2-4*b)).Point=0 := by
  rw [← finite_iff_rank_zero, ← finite_iff_rank_zero]
  constructor
  · intro h
    exact finite_source (-2*a) (a^2-4*b) 2 a b (by norm_num) (by ring) (by ring)
  · intro h
    exact finite_source a b 1 (-2*a) (a^2-4*b) (by norm_num) (by ring) (by ring)

end BSDTwoIsogeny

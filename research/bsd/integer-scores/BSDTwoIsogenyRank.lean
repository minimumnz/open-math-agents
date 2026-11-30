import BSDCongruentContinuation

/-! Finite rational fibers for the degree-two maps from 32.a1 and 32.a2 to y²=x³−x. -/

namespace BSDTwoIsogeny

def curve {R : Type*} [Ring R] (t : R) : WeierstrassCurve R := ⟨0,0,0,-11,-14*t⟩

/-- A monic quadratic has finitely many rational roots. -/
theorem finite_quadratic (a b : ℚ) : {x : ℚ | x^2+a*x+b=0}.Finite := by
  classical
  by_cases he : ∃ z : ℚ, z^2+a*z+b=0
  · obtain ⟨z,hz⟩ := he
    apply (Set.toFinite ({z,-a-z} : Set ℚ)).subset
    intro x hx
    change x^2+a*x+b=0 at hx
    have h : (x-z)*(x+a+z)=0 := by linear_combination hx-hz
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (by linarith)
    · exact Set.mem_insert_of_mem _ (by simp [show x=-a-z by linarith])
  · have h : {x : ℚ | x^2+a*x+b=0} = ∅ := by ext x; simp; exact fun hx ↦ he ⟨x,hx⟩
    rw [h]; exact Set.finite_empty

private def abscissa : OMACM8.E1.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

/-- Finiteness of the original rank-zero Mordell-Weil group and quadratic fibers
of the dual two-isogeny imply rank zero for each target model. -/
theorem rank_zero (t : ℚ) (ht : t=1 ∨ t = -1) :
    Module.finrank ℤ (curve t).toAffine.Point = 0 := by
  classical
  let : OMACM8.E1.IsElliptic := OMACM8.isElliptic_E1
  let : Module.Finite ℤ OMACM8.E1.Point :=
    Module.Finite.iff_addGroup_fg.mpr WeierstrassCurve.Affine.fg_point_of_numberField
  let : Finite OMACM8.E1.Point := Module.finite_of_fg_torsion _
    (Module.finrank_eq_zero_iff_isTorsion.mp OMACM8.finrank_point_E1)
  let s : Set ℚ := insert (-2*t) (⋃ X ∈ Set.range abscissa,
    {x : ℚ | x^2+(2*t-4*X)*x+(1-8*X*t)=0})
  have hs : s.Finite := ((Set.finite_range abscissa).biUnion (fun X _ ↦ finite_quadratic _ _)).insert _
  let v : Set ℚ := ⋃ x ∈ s, {y : ℚ | y^2+0*y+(-(x^3-11*x-14*t))=0}
  have hv : v.Finite := hs.biUnion fun x _ ↦ finite_quadratic _ _
  let : Finite (curve t).toAffine.Point := by
    apply OMACM8.cm8Rn1_finite_point_of_finite _ (hs.prod hv)
    intro x y h
    have hy : y^2=x^3-11*x-14*t := by
      simpa [WeierstrassCurve.Affine.equation_iff, curve, sub_eq_add_neg, add_assoc] using h.1
    have hx : x ∈ s := by
      let u := x+2*t
      by_cases hu : u=0
      · exact Or.inl (by dsimp [u] at hu; linarith)
      let X := (u^2-2*t*u+1)/(4*u)
      let Y := y*(1-u^2)/(8*u^2)
      have hmap : Y^2 = X^3-X := by
        dsimp [Y,X]
        field_simp [hu]
        rw [hy]
        rcases ht with rfl | rfl <;> dsimp [u] <;> ring
      have heq : OMACM8.E1.Equation X Y := by
        simpa [WeierstrassCurve.Affine.equation_iff, OMACM8.E1, sub_eq_add_neg] using hmap
      let P := WeierstrassCurve.Affine.Point.mk heq
      have hX : X ∈ Set.range abscissa := ⟨P,rfl⟩
      apply Set.mem_insert_of_mem
      apply Set.mem_iUnion_of_mem X
      apply Set.mem_iUnion_of_mem hX
      change x^2+(2*t-4*X)*x+(1-8*X*t)=0
      dsimp [X]
      field_simp [hu]; dsimp [u]; ring
    refine ⟨hx, Set.mem_iUnion_of_mem x (Set.mem_iUnion_of_mem hx ?_)⟩
    change y^2+0*y+(-(x^3-11*x-14*t))=0
    rw [hy]; ring
  exact OMACM8.cm8Rn1_finrank_int_of_finite _

end BSDTwoIsogeny

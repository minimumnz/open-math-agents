import BSDShortCubicIntegers

/-! The determinant of the cubic power order inside the full integral basis.
Its square times the field discriminant is the discriminant of the cubic. -/
namespace BSDShortCubicIndex
open BSDShortCubicField BSDShortCubicIntegers NumberField Module
open scoped NumberField Matrix
noncomputable section
variable (A B : ℤ) [Fact (Irreducible (f A B))]

private def ib : Basis (Fin 3) ℤ (R A B) := (RingOfIntegers.basis (F A B)).reindex
  (Basis.indexEquiv (integralBasis (F A B)) (basis A B))

private def powers (i : Fin 3) := (root A B)^i.val
private def matrix := (ib A B).toMatrix (powers A B)
def indexDet := (matrix A B).det

theorem discr_index : delta A B=(indexDet A B)^2*NumberField.discr (F A B) := by
  have eq : ((ib A B : Fin 3 → R A B) ᵥ* (matrix A B).map (algebraMap ℤ (R A B)))=powers A B := by
    funext j
    simpa only [matrix,Matrix.vecMul,dotProduct,Matrix.map_apply,Algebra.smul_def,mul_comm] using
      (ib A B).sum_toMatrix_smul_self (powers A B) j
  have H := Algebra.discr_of_matrix_vecMul (ib A B : Fin 3 → R A B) (matrix A B)
  rw [eq,NumberField.discr_eq_discr _ (ib A B)] at H
  exact (power_discr A B).symm.trans H

theorem coordinates (z : R A B) : ∃ a b c : ℤ, (indexDet A B:R A B)*z =
    a+b*root A B+c*root A B^2 := by
  let e := ib A B
  let M := matrix A B
  let w := M.cramer (e.repr z)
  have eq : ∑ i, w i • powers A B i = indexDet A B • z := by
    apply e.repr.injective
    ext j
    have h := congrFun (Matrix.mulVec_cramer M (e.repr z)) j
    change (e.repr (∑ i, w i • powers A B i)) j=(e.repr (indexDet A B • z)) j
    rw [map_sum, map_smul]
    simp only [Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,smul_eq_mul]
    simpa only [w,M,matrix,indexDet,e,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,
      Basis.toMatrix_apply,mul_comm] using h
  refine ⟨w 0,w 1,w 2,?_⟩
  simpa [Fin.sum_univ_three,powers,Algebra.smul_def,zsmul_eq_mul] using eq.symm

end
end BSDShortCubicIndex

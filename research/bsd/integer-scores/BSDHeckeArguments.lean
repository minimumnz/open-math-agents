import BSDHeckeRepresentatives

/-! The two upper-triangular shapes give the explicit analytic summands of T_p. -/
namespace BSDHeckeArguments
open BSDHeckeRepresentatives BSDHeckeTriangularMatrices UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm
noncomputable section
variable (p : ℕ) [Fact p.Prime]

private theorem real_det (i : Idx p) : (realMatrix p i).det.val=(p:ℝ) := by
  change (realMatrix p i).val.det=_
  rw [matrix,←RingHom.mapMatrix_apply,←RingHom.map_det,(determinant _ _).1]
  simp

private theorem infmat : (realMatrix p none).val=!![(p:ℝ),0;0,1] := by
  rw [matrix]; ext a b; fin_cases a <;> fin_cases b <;> simp [rep,lift]

private theorem finmat (r : ZMod p) : (realMatrix p (some r)).val=!![1,(r.val:ℝ);0,p] := by
  rw [matrix]; ext a b; fin_cases a <;> fin_cases b <;> simp [rep,lift]

theorem infinity_arg (z : ℍ) : ↑(realMatrix p none • z)=(p:ℂ)*z := by
  rw [coe_smul_of_det_pos (positive p none)]; simp [num,denom,infmat]

theorem finite_arg (r : ZMod p) (z : ℍ) : ↑(realMatrix p (some r) • z)=((z:ℂ)+r.val)/p := by
  rw [coe_smul_of_det_pos (positive p (some r))]; simp [num,denom,finmat]
  simp only [ZMod.cast_eq_val,Complex.ofReal_natCast]

theorem infinity_term (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(2:ℤ)] realMatrix p none) z=(p:ℂ)*f (realMatrix p none • z) := by
  rw [ModularForm.slash_apply,UpperHalfPlane.σ,if_pos (positive p none),abs_of_pos (positive p none),real_det]
  simp [denom,infmat,mul_comm]

theorem finite_term (r : ZMod p) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(2:ℤ)] realMatrix p (some r)) z=(p:ℂ)⁻¹*f (realMatrix p (some r) • z) := by
  rw [ModularForm.slash_apply,UpperHalfPlane.σ,if_pos (positive p (some r)),abs_of_pos (positive p _),real_det]
  have ne : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp [denom,finmat,_root_.zpow_neg]
  field_simp

end
end BSDHeckeArguments

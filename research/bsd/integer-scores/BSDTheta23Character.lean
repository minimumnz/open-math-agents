import BSDTheta23Rows

/-! Scalar transformation law of the two binary theta series on Γ₀(23). -/
namespace BSDTheta23Character
open BSDTheta23Gluing BSDTheta23Rows BSDTheta23Scalar Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups ModularForm
noncomputable section
private abbrev K := ZMod 23
abbrev theta (f : Family) := BSDBinaryHolomorphic.theta (BSDTheta23Vacuum.lattice f)

def column (g : SL(2,ℤ)) (w : K × K) : K × K :=
  (((g 1 1:ℤ):K)*w.1+((g 0 1:ℤ):K)*w.2,((g 1 0:ℤ):K)*w.1+((g 0 0:ℤ):K)*w.2)

private theorem one_col (w : K × K) : column 1 w=w := by
  rcases w with ⟨u,v⟩; simp [column]

private theorem mul_col (g h : SL(2,ℤ)) (w : K × K) : column (g*h) w=column h (column g w) := by
  ext <;> simp [column,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem covariance (f : Family) (g : SL(2,ℤ)) (w : K × K) :
    row f w.1 w.2 ∣[(1:ℤ)] g=row f (column g w).1 (column g w).2 := by
  have mem : g∈Subgroup.closure {S,T} := by simp [SpecialLinearGroup.SL2Z_generators]
  induction mem using Subgroup.closure_induction generalizing w with
  | one => rw [one_col,SlashAction.slash_one]
  | mem γ h =>
    rcases (Set.mem_insert_iff.mp h) with rfl|h
    · rw [row_S]; simp [column,S]
    · obtain rfl := Set.mem_singleton_iff.mp h
      rw [row_T]; simp [column,T]
  | mul g h _ _ ihg ihh =>
    rw [SlashAction.slash_mul,ihg,ihh,mul_col]
  | inv g _ ih =>
    have h := ih (column g⁻¹ w)
    rw [←mul_col,inv_mul_cancel,one_col] at h
    rw [←h,←SlashAction.slash_mul,mul_inv_cancel,SlashAction.slash_one]

theorem nonzero_gauss : gauss psi≠0 := by
  intro h
  have ns := gauss_sq psi nontrivial; rw [h] at ns; norm_num at ns

theorem at_column_zero (f : Family) (u : K) :
    row f u 0 = ((chi u:ℂ)*gauss psi) • theta f := funext (vacuum_row f u)

/-- Both reduced classes have exactly the same quadratic character. -/
theorem transform (f : Family) (g : SL(2,ℤ)) (hc : ((g 1 0:ℤ):ZMod 23)=0) :
    theta f ∣[(1:ℤ)] g=(chi ((g 1 1:ℤ):ZMod 23):ℂ) • theta f := by
  have h := covariance f g (1,0)
  have c : chi 1=1 := by decide +kernel
  simp only [column,mul_one,mul_zero,add_zero,hc,at_column_zero,
    c,Int.cast_one,one_mul,ModularForm.SL_smul_slash] at h
  funext z
  have e := congrFun h z
  simp only [Pi.smul_apply,smul_eq_mul] at e ⊢
  apply mul_left_cancel₀ nonzero_gauss
  rw [e]; ring

end
end BSDTheta23Character

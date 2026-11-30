import BSDHeckeArguments
import BSDHeckeModularForm

/-! The invariant hyperbolic norm gives the elementary bound |a_p| ≤ p+1
for any weight-two cuspidal Hecke eigenform on Γ₀(N). -/
namespace BSDHeckeEigenvalueBound
open UpperHalfPlane BSDHeckeModularForm BSDHeckeRepresentatives
open scoped ModularForm MatrixGroups
noncomputable section
private def size (F : ℍ → ℂ) (z : ℍ) := ‖F z‖*z.im

private theorem size_slash (F : ℍ → ℂ) (A : GL (Fin 2) ℝ) (pos : 0<A.det.val) (z : ℍ) :
    size (F ∣[(2:ℤ)] A) z=size F (A • z) := by
  have eq := congrArg norm (petersson_slash 2 F F A z)
  simp only [sub_self,zpow_zero,one_mul,UpperHalfPlane.σ,if_pos pos,
    ContinuousAlgEquiv.refl_apply] at eq
  have sq (G : ℍ → ℂ) (w : ℍ) : ‖petersson 2 G G w‖=(size G w)^2 := by
    simp [petersson,size,abs_of_pos w.im_pos,pow_two]
    ring
  rw [sq,sq] at eq
  exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) z.im_pos.le)
    (mul_nonneg (norm_nonneg _) (A • z).im_pos.le)).mp eq

theorem bound {N : ℕ} [NeZero N] (p : ℕ) [Fact p.Prime] (cop : N.Coprime p)
    (f : ModularForm (group N) 2) (cusp : ModularForm.IsCuspForm f)
    (nonzero : ∃ z : ℍ, f z≠0) (a : ℂ)
    (eigen : (operator p cop 2 f : ℍ → ℂ)=a • (f : ℍ → ℂ)) : ‖a‖≤p+1 := by
  obtain ⟨g,hg⟩ := cusp
  obtain ⟨C,hC⟩ := CuspFormClass.exists_bound g
  have bounded : BddAbove (Set.range (size f)) := by
    refine ⟨C,?_⟩
    rintro _ ⟨z,rfl⟩
    have val : g z=f z := by rw [←hg]; rfl
    have le := hC z
    norm_num [val] at le
    exact (le_div_iff₀ z.im_pos).mp le
  let M := sSup (Set.range (size f))
  have major (z : ℍ) : size f z≤M := le_csSup bounded ⟨z,rfl⟩
  obtain ⟨w,hw⟩ := nonzero
  have posM : 0<M := lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr hw) w.im_pos) (major w)
  have est (z : ℍ) : ‖a‖*size f z≤(p+1)*M := by
    have E := congrFun eigen z
    change operator p cop 2 f z=a*f z at E
    have normle := norm_sum_le (Finset.univ : Finset (Idx p))
      (fun i ↦ ((f : ℍ → ℂ) ∣[(2:ℤ)] realMatrix p i) z)
    rw [←value p cop 2 f z,E,norm_mul] at normle
    calc
      _ = (‖a‖*‖f z‖)*z.im := by simp [size,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right normle z.im_pos.le
      _ = ∑ i : Idx p, size ((f : ℍ → ℂ) ∣[(2:ℤ)] realMatrix p i) z := by rw [Finset.sum_mul]; rfl
      _ ≤ ∑ _i : Idx p, M := Finset.sum_le_sum (fun i _ ↦ by rw [size_slash _ _ (positive p i)]; exact major _)
      _ = _ := by simp [Idx,ZMod.card]
  by_cases ha : a=0
  · simp [ha]; positivity
  have pa := norm_pos_iff.mpr ha
  have ub : M≤((p+1)*M)/‖a‖ := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨z,rfl⟩
    apply (le_div_iff₀ pa).mpr
    simpa [mul_comm (size f z)] using est z
  have e := (le_div_iff₀ pa).mp ub
  exact (mul_le_mul_iff_left₀ posM).mp (by simpa [mul_comm M] using e)

end
end BSDHeckeEigenvalueBound

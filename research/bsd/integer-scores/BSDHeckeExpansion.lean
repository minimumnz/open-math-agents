import BSDHeckeModularForm
import BSDHeckeArguments
import BSDHeckeFourierFilter

/-! The Fourier coefficients of the weight-two Hecke operator on any Γ₀(N). -/
namespace BSDHeckeExpansion
open BSDHeckeArguments BSDHeckeRepresentatives BSDHeckeModularForm BSDHeckeFourierFilter
open UpperHalfPlane CongruenceSubgroup
open scoped ModularForm MatrixGroups
noncomputable section
variable {N : ℕ} [NeZero N] (p : ℕ) [Fact p.Prime]

omit [NeZero N] in
private theorem period : (1:ℝ)∈(group N).strictPeriods := by
  change _ ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
  simp

theorem coefficient (cop : N.Coprime p) (f : ModularForm (group N) 2) (n : ℕ) :
    (qExpansion 1 (operator p cop 2 f)).coeff n=(qExpansion 1 f).coeff (p*n) +
      (if p∣n then (p:ℂ)*(qExpansion 1 f).coeff (n/p) else 0) := by
  let c := fun m ↦ (qExpansion 1 f).coeff m
  change _=c (p*n)+_
  symm
  apply ModularFormClass.qExpansion_coeff_unique one_pos period (f:=operator p cop 2 f)
    (c:=fun j ↦ c (p*j)+(if p∣j then (p:ℂ)*c (j/p) else 0))
  intro z
  have series (w : ℍ) : HasSum (fun j ↦ c j*Q w^j) (f w) :=
    ModularForm.hasSum_qExpansion f one_pos period w
  have hi := old p c (z:=(z:ℂ)) (v:=f (realMatrix p none • z))
    (by simpa only [infinity_arg] using series (realMatrix p none • z))
  have hf := average p c (z:=(z:ℂ)) (fun r ↦ f (realMatrix p (some r) • z))
    (by intro r; simpa only [finite_arg] using series (realMatrix p (some r) • z))
  rw [value,Fintype.sum_option,infinity_term]
  simp_rw [finite_term]
  simpa only [smul_eq_mul,add_mul,Pi.add_apply,add_comm (∑ _, _)] using hf.add hi

end
end BSDHeckeExpansion

import BSDTheta23Inversion
import BSDTheta23Translation
import BSDTheta23Vacuum
import BSDTheta23Scalar

/-! The analytic slash actions on finite linear combinations of the binary
theta components. The relation (ST)³ = S² fixes the Gauss normalization. -/
namespace BSDTheta23Rows
open BSDTheta23Gluing BSDTheta23Scalar UpperHalfPlane Matrix.SpecialLinearGroup ModularGroup
open scoped ModularForm MatrixGroups
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
abbrev K := ZMod 23
abbrev psi : AddChar K ℂ := ZMod.stdAddChar

theorem nontrivial : psi≠1 := by
  intro e; have h := congrArg (fun a : AddChar K ℂ ↦ a 1) e
  have : psi (1:K)=psi 0 := by simpa [AddChar.map_zero_eq_one] using h
  exact one_ne_zero (ZMod.injective_stdAddChar this)

def indexEquiv : K ≃ Fin 23 := (ZMod.finEquiv 23).toEquiv.symm
private theorem code (x : K) : ((indexEquiv x).val:K)=x := ZMod.natCast_zmod_val x
def binary (f : Family) (x : K) (z : ℂ) := series f (indexEquiv x) z

private theorem binary_T (f : Family) (x : K) (z : ℂ) (hz : 0<z.im) :
    binary f x (z+1)=psi (x^2)*binary f x z := by
  unfold binary; rw [BSDTheta23Translation.translation f _ z hz,code]

private theorem binary_S (f : Family) (x : K) (z : ℂ) (hz : 0<z.im) :
    binary f x (-z⁻¹)=(-Complex.I*z/(Real.sqrt 23:ℝ))*
      ∑ y : K, psi (2*x*y)*binary f y z := by
  unfold binary
  rw [show -z⁻¹=(-1:ℂ)/z by ring,BSDTheta23Inversion.inversion f _ z hz,code]
  congr 1


def row (f : Family) (u v : K) (z : ℍ) :=
  ∑ x : K, vector psi u v x * binary f x z

def factor : ℂ := (-Complex.I/(Real.sqrt 23:ℝ))*gauss psi

theorem row_T (f : Family) (u v : K) :
    row f u v ∣[(1:ℤ)] T=row f (u+v) v := by
  funext z
  have dt : denom T (z:ℂ)=1 := by simp [ModularGroup.T,denom]
  rw [ModularForm.SL_slash_apply,dt,one_zpow,mul_one,modular_T_smul]
  change (∑ x : K, vector psi u v x*binary f x (1+(z:ℂ)))=_
  rw [add_comm (1:ℂ)]
  apply Finset.sum_congr rfl; intro x _
  rw [binary_T f x z z.im_pos,←mul_assoc,mul_comm (vector psi u v x),transform_T]

private theorem kernel (u v y : K) :
    (∑ x : K, vector psi u v x * psi (2*x*y))=gauss psi*vector psi (-v) u y := by
  have nz : gauss psi≠0 := by
    intro e; have h := gauss_sq psi nontrivial; rw [e] at h; norm_num at h
  have even (x : K) : vector psi u v (-x)=vector psi u v x := by by_cases hv : v=0 <;> simp [vector,hv]
  have eq := Equiv.sum_comp (Equiv.neg K) (fun x ↦ vector psi u v x * psi (-2*x*y))
  simp only [Equiv.neg_apply,even,neg_mul_neg] at eq
  rw [eq]
  have s := transform_S psi nontrivial u v y
  unfold BSDTheta23Scalar.fourier at s
  exact (inv_mul_eq_iff_eq_mul₀ nz).mp s

theorem row_S_factor (f : Family) (u v : K) :
    row f u v ∣[(1:ℤ)] S=factor • row f (-v) u := by
  funext z
  rw [SlashInvariantForm.slash_S_apply]
  change (∑ x : K, vector psi u v x * binary f x ((-(z:ℂ))⁻¹))*(z:ℂ)^(-(1:ℤ))=_
  simp only [inv_neg,zpow_neg,zpow_one,Pi.smul_apply,smul_eq_mul]
  simp_rw [binary_S f _ z z.im_pos]
  have zn := z.ne_zero
  let c := -Complex.I*(z:ℂ)/(Real.sqrt 23:ℝ)
  have re (x : K) : vector psi u v x*(c*∑ y : K, psi (2*x*y)*binary f y z)=
      c*(∑ y : K, vector psi u v x*psi (2*x*y)*binary f y z) := by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _; ring
  change (∑ x : K, vector psi u v x*(c*_))*_=_
  simp_rw [re,←Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,kernel,mul_assoc,←Finset.mul_sum]
  change _=factor*∑ x : K, vector psi (-v) u x*binary f x z
  dsimp [c,factor]; field_simp

theorem vacuum_row (f : Family) (u : K) (z : ℍ) :
    row f u 0 z=(chi u:ℂ)*gauss psi*BSDBinaryHolomorphic.theta (BSDTheta23Vacuum.lattice f) z := by
  have eq : binary f 0 z=BSDBinaryHolomorphic.theta (BSDTheta23Vacuum.lattice f) z := by
    change series f (indexEquiv 0) z=_
    rw [show indexEquiv 0=0 by decide +kernel,BSDTheta23Vacuum.vacuum]
  simp [row,vector,mul_ite,ite_mul,eq]

private theorem row_ne (f : Family) : row f (-1) 0 ≠ 0 := by
  intro eq
  have nz : gauss psi≠0 := by intro h; have s := gauss_sq psi nontrivial; rw [h] at s; norm_num at s
  have ch : chi (-1)= -1 := by decide +kernel
  have bad : BSDBinaryHolomorphic.theta (BSDTheta23Vacuum.lattice f)=0 := by
    funext z
    have h := congrFun eq z
    rw [vacuum_row,ch] at h
    simpa [nz] using h
  have h := BSDBinaryHolomorphic.expansion (BSDTheta23Vacuum.lattice f) 0
  rw [bad,qExpansion_zero] at h
  have one : BSDBinaryRepresentations.rep (BSDTheta23Vacuum.lattice f) 0=1 := by cases f <;> decide +kernel
  simp [one] at h

theorem factor_one : factor=1 := by
  let f := Family.principal
  have mat : (S*T)^3=S*S := by decide +kernel
  have e := congrArg (fun γ : SL(2,ℤ) ↦ row f 1 0 ∣[(1:ℤ)] γ) mat
  simp only [pow_succ,pow_zero,one_mul,SlashAction.slash_mul,row_S_factor,row_T,
    ModularForm.SL_smul_slash,smul_smul,neg_zero,zero_add,add_zero,neg_add_cancel] at e
  have n := row_ne f
  obtain ⟨z,hz⟩ : ∃ z : ℍ, row f (-1) 0 z≠0 := by
    by_contra! h; exact n (funext h)
  have h := congrFun e z
  change (factor*factor*factor)*row f (-1) 0 z=(factor*factor)*row f (-1) 0 z at h
  have nz : factor≠0 := by
    have g : gauss psi≠0 := by intro b; have s := gauss_sq psi nontrivial; rw [b] at s; norm_num at s
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr (by positivity))) g
  apply mul_left_cancel₀ (mul_ne_zero nz nz)
  simpa using mul_right_cancel₀ hz h

theorem row_S (f : Family) (u v : K) :
    row f u v ∣[(1:ℤ)] S=row f (-v) u := by rw [row_S_factor,factor_one,one_smul]

end
end BSDTheta23Rows

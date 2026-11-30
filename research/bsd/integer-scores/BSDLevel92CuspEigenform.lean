import BSDLevel92Eigenform
import BSDHeckeBoundary
import BSDHeckeEigenvalueBound

/-! Vanishing at all cusps follows from T₂₇₇, since 277 ≡ 1 modulo 92.
Consequently every good-prime theta eigenvalue has absolute value at most p+1. -/
namespace BSDLevel92CuspEigenform
open BSDOddThetaCoefficients BSDLevel92Inputs BSDLevel92ThetaForms BSDHeckeModularForm
open UpperHalfPlane PowerSeries
open scoped ModularForm PowerSeries MatrixGroups
noncomputable section
private abbrev Γ := BSDHeckeModularForm.group 92

private theorem exists_form : ∃ f : ModularForm Γ 2, qExpansion 1 f=liftSeries F := by
  obtain ⟨_,_,_,f,_,_,_,h⟩ := BSDLevel92DifferentialIdentity.weight_two
  exact ⟨f,h⟩

def form : ModularForm Γ 2 := exists_form.choose

theorem coefficients (n : ℕ) : (qExpansion 1 form).coeff n=(coefficient n:ℂ) := by
  rw [show qExpansion 1 form=liftSeries F from exists_form.choose_spec,coeff_map]
  have e : coeff n F=coefficient n := by
    cases n with
    | zero => rw [F,coeff_zero_X_mul,even_zero (by decide : 2∣0)]
    | succ n => rw [F,coeff_succ_X_mul,BSDLevel92Coordinate.differential,coeff_mk]
  rw [e]; rfl

private theorem period : (1:ℝ)∈Γ.strictPeriods := by
  change _ ∈ (CongruenceSubgroup.Gamma0 92 : Subgroup (GL (Fin 2) ℝ)).strictPeriods; simp

theorem eigen (p : ℕ) [Fact p.Prime] (h2 : p≠2) (h23 : p≠23) :
    operator p (BSDLevel92Eigenform.coprime p Fact.out h2 h23) 2 form=
      (coefficient p:ℂ) • form := by
  let T := operator p (BSDLevel92Eigenform.coprime p Fact.out h2 h23) 2 form
  let S : ModularForm Γ 2 := (coefficient p:ℂ) • form
  have hf (n : ℕ) : coeff n (qExpansion 1 T)=((BSDLevel92HeckeTest.transform p n:ℤ):ℂ) := by
    rw [show T=operator p (BSDLevel92Eigenform.coprime p Fact.out h2 h23) 2 form from rfl,
      BSDHeckeExpansion.coefficient,coefficients,coefficients,BSDLevel92HeckeTest.transform]
    split_ifs <;> push_cast <;> ring
  have hs (n : ℕ) : coeff n (qExpansion 1 S)=(coefficient p:ℂ)*coefficient n := by
    rw [show qExpansion 1 S=(coefficient p:ℂ) • qExpansion 1 form from
      ModularForm.qExpansion_smul one_pos period (coefficient p:ℂ) form,map_smul,coefficients,smul_eq_mul]
  apply sub_eq_zero.mp
  apply BSDLevel92HeckeTest.weight_two_sturm
  intro n _
  have eq : qExpansion 1 (T-S)=qExpansion 1 T-qExpansion 1 S := ModularForm.qExpansion_sub one_pos period T S
  change coeff n (qExpansion 1 (T-S))=0
  rw [eq,map_sub,hf,hs,BSDLevel92Eigenform.eigen p n Fact.out h2 h23,Int.cast_mul,sub_self]

private theorem nonzero : ∃ z : ℍ, form z≠0 := by
  by_contra! zero
  have h : form=0 := by ext z; exact zero z
  have c := coefficients 1
  rw [h] at c
  change coeff 1 (qExpansion 1 (0 : ℍ → ℂ))=_ at c
  rw [qExpansion_zero,map_zero] at c
  norm_num [show coefficient 1=1 by decide +kernel] at c

private instance : Fact (Nat.Prime 277) := ⟨by norm_num⟩

private theorem at277 : coefficient 277≠278 := by
  have h := BSDLevel92DifferentialIdentity.trace_mod 277 (by decide) (by decide)
  have disc : (BSDShortCubicIntegers.delta (-1) 1:ZMod 277)≠0 := by decide +kernel
  let : (BSDRankZeroIsogenyClass.short ((-1:ℤ):ℚ) ((1:ℤ):ℚ)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero]
    norm_num [BSDRankZeroIsogenyClass.short,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  have ht := BSDShortFourierCoefficients.good_trace (-1) 1 277 (by decide) disc
  have ne : (BSDShortFourierCoefficients.trace (-1) 1 277:ZMod 277)≠(278:ℤ) := by decide +kernel
  intro eq; apply ne
  rw [←ht]
  simpa only [Int.cast_neg,Int.cast_one,eq,Int.cast_ofNat] using h.symm

theorem cusp : ModularForm.IsCuspForm form := by
  have e := eigen 277 (by decide) (by decide)
  apply BSDHeckeBoundary.cuspidal 277 (by decide) _ form (coefficient 277:ℂ)
  · norm_num; exact_mod_cast at277
  · rw [e]; rfl

theorem bound (p : ℕ) [Fact p.Prime] (h2 : p≠2) (h23 : p≠23) :
    |coefficient p| ≤ (p:ℤ)+1 := by
  have h := BSDHeckeEigenvalueBound.bound p (BSDLevel92Eigenform.coprime p Fact.out h2 h23)
    form cusp nonzero (coefficient p:ℂ) (by rw [eigen p h2 h23]; rfl)
  exact_mod_cast (show |(coefficient p:ℝ)|≤(p:ℝ)+1 by simpa using h)

end
end BSDLevel92CuspEigenform

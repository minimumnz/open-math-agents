import BSDHeckeRepresentatives

/-! The good-prime Hecke operator preserves holomorphic forms on Γ₀(N).
The weight-two normalization comes from the determinant factor in the slash action. -/
namespace BSDHeckeModularForm
open BSDHeckeRepresentatives BSDHeckeTriangularMatrices BSDHeckeProjectiveRows
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped ModularForm MatrixGroups Pointwise
noncomputable section
abbrev group (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := Gamma0 N
variable {N : ℕ} [NeZero N] (p : ℕ) [Fact p.Prime]

private theorem term_bound {c : OnePoint ℝ} (hc : IsCusp c (group N)) (k : ℤ)
    (f : ModularForm (group N) k) (i : Idx p) :
    c.IsBoundedAt ((f : ℍ → ℂ) ∣[k] realMatrix p i) k := by
  let Δ := ConjAct.toConjAct (realMatrix p i)⁻¹ • group N
  have hA : Δ.IsArithmetic := by
    simpa [Δ,realMatrix,←map_inv] using! Subgroup.IsArithmetic.conj (group N) (rational p i)⁻¹
  have h := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
  exact (ModularForm.translate f (realMatrix p i)).bdd_at_cusps'
    (show IsCusp c Δ from (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr h)

def operator (cop : N.Coprime p) (k : ℤ) (f : ModularForm (group N) k) :
    ModularForm (group N) k where
  toFun := ∑ i : Idx p, (f : ℍ → ℂ) ∣[k] realMatrix p i
  holo' := .sum (fun i _ ↦ (ModularForm.translate f (realMatrix p i)).holo')
  slash_action_eq' g hg := by
    obtain ⟨γ,hγ,rfl⟩ := hg
    rw [SlashAction.sum_slash]
    have t (i : Idx p) :
        ((f : ℍ → ℂ) ∣[k] realMatrix p i) ∣[k] mapGL ℝ γ=(f : ℍ → ℂ) ∣[k] realMatrix p (direction p γ i) := by
      rw [←SlashAction.slash_mul,intertwines,SlashAction.slash_mul,
        SlashInvariantFormClass.slash_action_eq f _ (show mapGL ℝ (left p γ i) ∈ group N from
          ⟨_,belongs p cop γ hγ i,rfl⟩)]
    change (∑ i : Idx p, ((f : ℍ → ℂ) ∣[k] realMatrix p i) ∣[k] mapGL ℝ γ)=_
    simp only [t]
    exact Equiv.sum_comp (perm (reduce p γ)) (fun j ↦ (f : ℍ → ℂ) ∣[k] realMatrix p j)
  bdd_at_cusps' {c} hc g hg := by
    change IsBoundedAtImInfty ((∑ i : Idx p, (f : ℍ → ℂ) ∣[k] realMatrix p i) ∣[k] g)
    rw [SlashAction.sum_slash,IsBoundedAtImInfty,Filter.BoundedAtFilter,Finset.sum_fn]
    exact .fun_sum (fun i _ ↦ term_bound p hc k f i g hg)

theorem value (cop : N.Coprime p) (k : ℤ) (f : ModularForm (group N) k) (z : ℍ) :
    operator p cop k f z=∑ i : Idx p, ((f : ℍ → ℂ) ∣[k] realMatrix p i) z := by
  change (∑ i : Idx p, (f : ℍ → ℂ) ∣[k] realMatrix p i) z=_
  simp only [Finset.sum_apply]
end
end BSDHeckeModularForm

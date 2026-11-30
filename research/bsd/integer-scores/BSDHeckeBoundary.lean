import BSDHeckeCuspRepresentatives
import BSDHeckeArguments

/-! A weight-two eigenform of T_p with p congruent to 1 modulo N
has zero residue at every cusp when its eigenvalue differs from p+1. -/
namespace BSDHeckeBoundary
open BSDHeckeCuspRepresentatives BSDHeckeRepresentatives BSDHeckeTriangularMatrices
open BSDHeckeModularForm BSDHeckeArguments Matrix Matrix.SpecialLinearGroup
open UpperHalfPlane Filter
open scoped ModularForm MatrixGroups Pointwise Topology
noncomputable section
variable {N : ℕ} [NeZero N] (p : ℕ) [Fact p.Prime]

private def row (f : ℍ → ℂ) (g : SL(2,ℤ)) := f ∣[(2:ℤ)] mapGL ℝ g

private theorem row_limit (f : ModularForm (group N) 2) (g : SL(2,ℤ)) :
    ∃ L : ℂ, Tendsto (row f g) atImInfty (𝓝 L) := by
  let Δ := ConjAct.toConjAct (mapGL ℝ g)⁻¹ • group N
  have e : (mapGL ℚ g).map (Rat.castHom ℝ)=mapGL ℝ g := by
    apply Units.ext; ext a b
    let z : ℤ := g a b
    change ((z:ℚ):ℝ)=(z:ℝ); simp
  have inst : Δ.IsArithmetic := by
    simpa only [map_inv,e,Δ] using Subgroup.IsArithmetic.conj (group N) (mapGL ℚ g)⁻¹
  let ff : ModularForm Δ 2 := ModularForm.translate f (mapGL ℝ g)
  let h := Δ.strictWidthInfty
  have hp : 0<h := Δ.strictWidthInfty_pos_iff.mpr Fact.out
  have hper : h∈Δ.strictPeriods := Δ.strictWidthInfty_mem_strictPeriods
  have an := ModularFormClass.analyticAt_cuspFunction_zero ff hp hper
  refine ⟨cuspFunction h ff 0,?_⟩
  exact (an.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hp)).congr
    (fun z ↦ SlashInvariantFormClass.eq_cuspFunction ff z hper hp.ne')

private def after (F : ℍ → ℂ) (i : Idx p) :=
  (F ∣[(2:ℤ)] mapGL ℝ (shift p i)⁻¹) ∣[(2:ℤ)] realMatrix p i

private theorem translated (hp : (p:ZMod N)=1) (cop : N.Coprime p)
    (f : ModularForm (group N) 2) (g : SL(2,ℤ)) :
    row (operator p cop 2 f) g=∑ j : Idx p, after p (row f g) j := by
  change (∑ i : Idx p, (f : ℍ → ℂ) ∣[(2:ℤ)] realMatrix p i) ∣[(2:ℤ)] mapGL ℝ g=_
  rw [SlashAction.sum_slash]
  have t (i : Idx p) : ((f : ℍ → ℂ) ∣[(2:ℤ)] realMatrix p i) ∣[(2:ℤ)] mapGL ℝ g=
      after p (row f g) (direction p g i) := by
    rw [←SlashAction.slash_mul,intertwines,SlashAction.slash_mul,rearrange p g i,map_mul,map_mul,
      SlashAction.slash_mul,SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f _ (show mapGL ℝ (correction p g i)∈group N from
        ⟨_,BSDHeckeCuspRepresentatives.belongs p hp g i,rfl⟩)]
    rfl
  simp only [t]
  exact Equiv.sum_comp (BSDHeckeProjectiveRows.perm (reduce p g)) (after p (row f g))

omit [Fact p.Prime] in
private theorem shift_mat (i : Idx p) : ((mapGL ℝ (shift p i)⁻¹).val)=!![1,-(offset p i:ℝ);0,1] := by
  change (((shift p i)⁻¹).val.map (Int.castRingHom ℝ))=_
  rw [shift,←_root_.zpow_neg,ModularGroup.coe_T_zpow]
  ext a b; fin_cases a <;> fin_cases b <;> simp

omit [Fact p.Prime] in
private theorem shifted_limit {F : ℍ → ℂ} {L : ℂ} (lim : Tendsto F atImInfty (𝓝 L)) (i : Idx p) :
    Tendsto (F ∣[(2:ℤ)] mapGL ℝ (shift p i)⁻¹) atImInfty (𝓝 L) := by
  let A := mapGL ℝ (shift p i)⁻¹
  have lower : A 1 0=0 := by rw [show A.val=_ from shift_mat p i]; rfl
  apply (lim.comp (tendsto_smul_atImInfty lower)).congr
  intro z
  have det : A.det.val=1 := by simp [A]
  have den : denom A z=1 := by
    unfold denom
    change (A.val 1 0:ℂ)*z+(A.val 1 1:ℂ)=1
    rw [show A.val=_ from shift_mat p i]; simp
  change F (A • z)=(F ∣[(2:ℤ)] A) z
  rw [ModularForm.slash_apply,UpperHalfPlane.σ,if_pos (by rw [det]; norm_num),den,det]
  simp

private theorem after_limit {F : ℍ → ℂ} {L : ℂ} (lim : Tendsto F atImInfty (𝓝 L)) (i : Idx p) :
    Tendsto (after p F i) atImInfty (𝓝 (i.elim ((p:ℂ)*L) (fun _ ↦ (p:ℂ)⁻¹*L))) := by
  have lower : realMatrix p i 1 0=0 := by
    rw [matrix]; cases i <;> simp [rep,lift]
  have h := (shifted_limit p lim i).comp (tendsto_smul_atImInfty lower)
  cases i with
  | none => exact (h.const_mul (p:ℂ)).congr (fun z ↦ (infinity_term p _ z).symm)
  | some r => exact (h.const_mul (p:ℂ)⁻¹).congr (fun z ↦ (finite_term p r _ z).symm)

theorem cuspidal (hp : (p:ZMod N)=1) (cop : N.Coprime p)
    (f : ModularForm (group N) 2) (a : ℂ) (ha : a≠p+1)
    (eigen : (operator p cop 2 f : ℍ → ℂ)=a • (f : ℍ → ℂ)) : ModularForm.IsCuspForm f := by
  apply (ModularForm.isCuspForm_iff f).mpr
  intro c hc
  have rat := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
  rw [OnePoint.isZeroAt_iff_forall_SL2Z rat]
  intro g _
  obtain ⟨L,lim⟩ := row_limit f g
  have e := translated p hp cop f g
  have scalar : row (operator p cop 2 f) g=a • row f g := by
    unfold row
    rw [eigen,ModularForm.smul_slash,UpperHalfPlane.σ,if_pos (by simp)]
    rfl
  have rhs := tendsto_finsetSum Finset.univ (fun (i : Idx p) _ ↦ after_limit p lim i)
  have lhs := lim.const_mul a
  have eq : a*L=(∑ i : Idx p, i.elim ((p:ℂ)*L) (fun _ ↦ (p:ℂ)⁻¹*L)) := by
    apply tendsto_nhds_unique lhs
    apply rhs.congr
    intro z
    have v := congrFun (scalar.symm.trans e) z
    simpa only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply] using v.symm
  rw [Fintype.sum_option] at eq
  have p0 : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp [ZMod.card,Option.elim,p0] at eq
  have z : L=0 := (mul_eq_zero.mp (show (a-(p+1))*L=0 by linear_combination eq)).resolve_left (sub_ne_zero.mpr ha)
  change Tendsto ((f : ℍ → ℂ) ∣[(2:ℤ)] g) atImInfty (𝓝 0)
  rw [ModularForm.SL_slash]
  simpa [row,z,mapGL,show algebraMap ℤ ℝ=Int.castRingHom ℝ from Subsingleton.elim ..] using lim

end
end BSDHeckeBoundary

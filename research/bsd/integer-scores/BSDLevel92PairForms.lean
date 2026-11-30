import BSDTheta23Cusps
import BSDLevel92Scaling
import BSDBinaryThetaDilation

/-! Each product of the six discriminant −23 theta functions is a holomorphic
weight-two form of trivial character on Γ₀(92). -/
namespace BSDLevel92PairForms
open BSDTheta23Character BSDTheta23Gluing BSDLevel92Scaling BSDTheta23Scalar
open BSDThetaProducts BSDBinaryRepresentations BSDTheta23Vacuum
open Matrix.SpecialLinearGroup UpperHalfPlane PowerSeries ModularForm CongruenceSubgroup
open scoped ModularForm MatrixGroups PowerSeries Pointwise
noncomputable section
private instance : BSDGamma92Index.level.IsArithmetic :=
  inferInstanceAs ((Gamma0 92 : Subgroup (GL (Fin 2) ℝ)).IsArithmetic)

def expansion (f : Family) (d : ℕ) : ℂ⟦X⟧ := mk fun n ↦ (rep (dilate d (lattice f)) n:ℂ)

private theorem values (f : Family) (d : ℕ) [NeZero d] :
    old f d=BSDBinaryHolomorphic.theta (dilate d (lattice f)) := by
  funext z; rw [old_value]
  exact (BSDBinaryThetaDilation.theta_scaled d (Nat.pos_of_ne_zero (NeZero.ne d)) _
    (by cases f <;> norm_num [lattice,BSDLevel92Theta.U,BSDLevel92Theta.V,BSDBinaryTheta.Reduced]) z _ (action d z)).symm

theorem old_expansion (f : Family) (d : ℕ) [NeZero d] : qExpansion 1 (old f d)=expansion f d := by
  rw [values]; ext n; rw [expansion,coeff_mk,BSDBinaryHolomorphic.expansion]

private theorem old_analytic (f : Family) (d : ℕ) [NeZero d] : AnalyticAt ℂ (cuspFunction 1 (old f d)) 0 := by
  rw [values]
  let F := dilate d (lattice f)
  have h := BSDSerreExpansion.cusp_germ (h:=1) (f:=BSDBinaryHolomorphic.theta F)
    (g:=(BSDBinaryHolomorphic.scalar F).sum) one_pos
  have z := BSDBinaryHolomorphic.disk (F:=F) (q:=0) (by simp)
  have a := (BSDBinaryHolomorphic.scalar F).analyticOnNhd 0 z
  exact a.congr (h a.continuousAt (fun _ ↦ rfl)).symm

private theorem bound {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) (f : Family) (d : ℕ) [NeZero d] :
    c.IsBoundedAt (old f d) 1 := by
  let Γ : Subgroup (GL (Fin 2) ℝ) := Gamma1 23
  let Δ := ConjAct.toConjAct (scale d)⁻¹ • Γ
  have hA : Δ.IsArithmetic := by
    simpa [Δ,scale,←map_inv] using! Subgroup.IsArithmetic.conj Γ (rational d)⁻¹
  let t := ModularForm.translate (BSDTheta23Cusps.form f) (scale d)
  exact t.bdd_at_cusps' (show IsCusp c Δ from (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr hc)

private theorem square (g : SL(2,ℤ)) (hg : g∈Gamma0 92) :
    (chi ((g 1 1:ℤ):ZMod 23):ℂ)^2=1 := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (Gamma0_mem.mp hg)
  have zero : ((g 1 0:ℤ):ZMod 23)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (dvd_trans (by decide : (23:ℤ)∣92) h)
  have det := g.property; rw [Matrix.det_fin_two] at det
  have cast := congrArg (fun a : ℤ ↦ (a:ZMod 23)) det
  push_cast at cast
  have ne : ((g 1 1:ℤ):ZMod 23)≠0 := by intro e; rw [zero,e] at cast; simp at cast
  have s : ∀ u : ZMod 23, u≠0 → chi u^2=1 := by decide +kernel
  exact_mod_cast s _ ne

def pair (f h : Family) (d e : ℕ) [NeZero d] [NeZero e] (hd : d∣4) (he : e∣4) :
    ModularForm BSDGamma92Index.level 2 where
  toFun := old f d * old h e
  holo' := ((BSDTheta23Cusps.form f).holo'.slash 1 (scale d)).mul
    ((BSDTheta23Cusps.form h).holo'.slash 1 (scale e))
  slash_action_eq' g hg := by
    obtain ⟨γ,hγ,rfl⟩ := hg
    have act : (old f d * old h e) ∣[(1:ℤ)+1] γ=old f d * old h e := by
      rw [mul_slash_SL2,BSDLevel92Scaling.slash f d hd γ hγ,BSDLevel92Scaling.slash h e he γ hγ]
      ext z; simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination (old f d z*old h e z)*square γ hγ
    rw [ModularForm.SL_slash] at act
    simpa [mapGL,show algebraMap ℤ ℝ=Int.castRingHom ℝ from Subsingleton.elim ..] using act
  bdd_at_cusps' {c} hc g hg := by
    have rationalC : IsCusp c 𝒮ℒ := by rwa [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    change IsBoundedAtImInfty ((old f d*old h e) ∣[(1:ℤ)+1] g)
    rw [mul_slash]
    exact (((bound rationalC f d) g hg).mul ((bound rationalC h e) g hg)).const_smul_left _

theorem pair_expansion (f h : Family) (d e : ℕ) [NeZero d] [NeZero e] (hd : d∣4) (he : e∣4) :
    qExpansion 1 (pair f h d e hd he)=expansion f d*expansion h e := by
  change qExpansion 1 (old f d*old h e)=_
  rw [qExpansion_mul (old_analytic f d) (old_analytic h e),old_expansion,old_expansion]

end
end BSDLevel92PairForms

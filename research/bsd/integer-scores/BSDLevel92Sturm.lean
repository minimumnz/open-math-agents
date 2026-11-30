import BSDLevel92Finite
import BSDGamma92Index
import BSDLevel92Hecke

/-! A modularity criterion for the level-92 differential equation. -/
namespace BSDLevel92Sturm
open PowerSeries BSDLevel92Coordinate BSDLevel92Finite BSDOddThetaCoefficients
open scoped PowerSeries ModularForm
noncomputable section

theorem identity_of_modular (f : ModularForm BSDGamma92Index.level 8)
    (expansion : UpperHalfPlane.qExpansion 1 f=map (Int.castRingHom ℂ) defect) : Identity := by
  have z : f=0 := BSDGamma92Index.weight_eight f (by
    intro n hn; rw [expansion,coeff_map,checked n hn,map_zero])
  have eq : map (Int.castRingHom ℂ) defect=0 := by rw [←expansion,z]; exact UpperHalfPlane.qExpansion_zero 1
  have zero : defect=0 := by
    ext n
    have h := congrArg (coeff (R:=ℂ) n) eq
    rw [coeff_map, map_zero] at h
    change ((coeff (R:=ℤ) n defect : ℤ):ℂ)=0 at h
    exact_mod_cast h
  rw [←raw_identity_iff]
  exact sub_eq_zero.mp zero

theorem weakBSD_of_modular (f : ModularForm BSDGamma92Index.level 8)
    (expansion : UpperHalfPlane.qExpansion 1 f=map (Int.castRingHom ℂ) defect)
    (hecke : BSDLevel92Hecke.Relations)
    (bound : ∀ p : ℕ, p.Prime → 16<p → p≠23 → 2*|coefficient p|<(p:ℤ)) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankZeroIsogenyClass.short (-1) 1) :=
  BSDLevel92Hecke.weakBSD (identity_of_modular f expansion) hecke bound

end
end BSDLevel92Sturm

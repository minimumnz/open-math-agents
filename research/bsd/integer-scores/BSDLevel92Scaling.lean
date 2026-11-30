import BSDTheta23Character
import BSDGamma92Index

/-! Scaling matrices and the integral conjugations of Γ₀(92) by d=1,2,4. -/
namespace BSDLevel92Scaling
open BSDTheta23Character BSDTheta23Gluing BSDTheta23Scalar
open UpperHalfPlane Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup ModularForm
open scoped MatrixGroups ModularForm
noncomputable section

def rational (d : ℕ) [NeZero d] : GL (Fin 2) ℚ := mkOfDetNeZero !![(d:ℚ),0;0,1]
  (by simpa [det_fin_two] using (show (d:ℚ)≠0 by exact_mod_cast NeZero.ne d))

def scale (d : ℕ) [NeZero d] : GL (Fin 2) ℝ := (rational d).map (Rat.castHom ℝ)

theorem matrix (d : ℕ) [NeZero d] : ((scale d : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)=!![(d:ℝ),0;0,1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scale,rational,GeneralLinearGroup.map]

theorem det_pos (d : ℕ) [NeZero d] : 0<(scale d).det.val := by
  change 0<Matrix.det ((scale d).val)
  rw [matrix]; simpa [det_fin_two] using (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d) : 0<(d:ℝ))

theorem action (d : ℕ) [NeZero d] (z : ℍ) : ↑(scale d • z)=(d:ℂ)*z := by
  rw [coe_smul_of_det_pos (det_pos d)]; simp [num,denom,matrix]

def old (f : Family) (d : ℕ) [NeZero d] := theta f ∣[(1:ℤ)] scale d

theorem old_value (f : Family) (d : ℕ) [NeZero d] (z : ℍ) : old f d z=theta f (scale d • z) := by
  rw [old,ModularForm.slash_apply,UpperHalfPlane.σ,if_pos (det_pos d)]
  simp [denom,matrix]

private def conjugate (d : ℕ) (g : SL(2,ℤ)) (h : (d:ℤ)∣g 1 0) : SL(2,ℤ) :=
  ⟨!![g 0 0, d*g 0 1; g 1 0/d,g 1 1],by
    have e := Int.ediv_mul_cancel h
    have det := g.property; rw [det_fin_two] at det ⊢
    simpa only [cons_val_zero,cons_val_one,of_apply,cons_val_fin_one,←mul_assoc,
      mul_comm (g 1 0 / (d:ℤ)),mul_assoc] using (show g 0 0*g 1 1-(d*g 0 1)*(g 1 0/d)=1 by
        linear_combination det - (g 0 1)*e)⟩

private theorem intertwine (d : ℕ) [NeZero d] (g : SL(2,ℤ)) (h : (d:ℤ)∣g 1 0) :
    scale d * mapGL ℝ g = mapGL ℝ (conjugate d g h) * scale d := by
  apply Units.ext
  change (scale d).val * _ = _ * (scale d).val
  rw [matrix]
  have eq : ((g 1 0/d:ℤ):ℝ)*(d:ℝ)=g 1 0 := by exact_mod_cast Int.ediv_mul_cancel h
  change !![(d:ℝ),0;0,1]*g.val.map (Int.castRingHom ℝ) =
    (!![g 0 0,d*g 0 1;g 1 0/d,g 1 1]).map (Int.castRingHom ℝ) * !![(d:ℝ),0;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply,Fin.sum_univ_two,eq,mul_comm (d:ℝ)]

theorem slash (f : Family) (d : ℕ) [NeZero d] (hd : d∣4) (g : SL(2,ℤ))
    (hg : g∈CongruenceSubgroup.Gamma0 92) :
    old f d ∣[(1:ℤ)] g=(chi ((g 1 1:ℤ):ZMod 23):ℂ) • old f d := by
  have gf : ((g 1 0:ℤ):ZMod 92)=0 := CongruenceSubgroup.Gamma0_mem.mp hg
  have dvd : (92:ℤ)∣g 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp gf
  have d4 : (d:ℤ)∣4 := by exact_mod_cast hd
  have dv : (d:ℤ)∣g 1 0 := dvd_trans d4 (dvd_trans (by decide : (4:ℤ)∣92) dvd)
  have de : (d:ℤ)*23∣g 1 0 := by
    apply dvd_trans _ dvd
    obtain ⟨k,hk⟩ := d4
    exact ⟨k,by linear_combination 23*hk⟩
  have gd : ((conjugate d g dv 1 0:ℤ):ZMod 23)=0 := by
    change ((g 1 0/d:ℤ):ZMod 23)=0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    rcases de with ⟨k,hk⟩
    rw [hk,show (d:ℤ)*23*k=d*(23*k) by ring,Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne d)]
    exact dvd_mul_right _ _
  have act := transform f (conjugate d g dv) gd
  have sg (h : SL(2,ℤ)) (F : ℍ → ℂ) : F ∣[(1:ℤ)] h= F ∣[(1:ℤ)] (mapGL ℝ h) := by
    rw [ModularForm.SL_slash]; congr 1
  rw [sg] at act ⊢
  unfold old
  rw [←SlashAction.slash_mul,intertwine d g dv,SlashAction.slash_mul,act,ModularForm.smul_slash,
    UpperHalfPlane.σ,if_pos (det_pos d)]
  rfl

end
end BSDLevel92Scaling

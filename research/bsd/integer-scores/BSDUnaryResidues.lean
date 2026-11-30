import BSDUnaryThetaFourier

/-! Periods, translation multipliers and finite character sums for unary theta components. -/
namespace BSDUnaryResidues
open BSDUnaryThetaFourier BSDWeilTheta Complex Real
noncomputable section

private theorem positive (m : ℕ) [NeZero m] {z : ℂ} (hz : 0<z.im) : 0<((m:ℂ)*z).im := by
  simpa [Complex.mul_im] using mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m) : 0<(m:ℝ)) hz

theorem index_add (m : ℕ) [NeZero m] (r k : ℤ) (z : ℂ) (hz : 0<z.im) :
    BSDUnaryThetaFourier.component m (r+k*m) z=BSDUnaryThetaFourier.component m r z := by
  apply (shifted_hasSum _ _ (positive m hz)).unique
  refine ((Equiv.addRight k).hasSum_iff.mpr (shifted_hasSum ((r:ℂ)/m) _ (positive m hz))).congr_fun ?_
  intro n
  change atom _ _ n=atom _ _ (n+k)
  unfold atom; congr 1; push_cast
  have nz : (m:ℂ)≠0 := by exact_mod_cast (NeZero.ne m)
  field_simp; ring

theorem index_mod (m : ℕ) [NeZero m] (r : ℤ) (z : ℂ) (hz : 0<z.im) :
    BSDUnaryThetaFourier.component m (r%m) z=BSDUnaryThetaFourier.component m r z := by
  simpa [Int.emod_add_ediv_mul] using (index_add m (r%m) (r/m) z hz).symm

theorem index_neg (m : ℕ) [NeZero m] (r : ℤ) (z : ℂ) (hz : 0<z.im) :
    BSDUnaryThetaFourier.component m (-r) z=BSDUnaryThetaFourier.component m r z := by
  apply (shifted_hasSum _ _ (positive m hz)).unique
  refine ((Equiv.neg ℤ).hasSum_iff.mpr (shifted_hasSum ((r:ℂ)/m) _ (positive m hz))).congr_fun ?_
  intro n; change atom _ _ n=atom _ _ (-n); unfold atom; congr 1; push_cast; ring

theorem translate (m : ℕ) [NeZero m] (hm : Even m) (r : ℤ) (z : ℂ) (hz : 0<z.im) :
    BSDUnaryThetaFourier.component m r (z+1)=Complex.exp (π*Complex.I*(r:ℂ)^2/m)*BSDUnaryThetaFourier.component m r z := by
  have hz' : 0<(z+1).im := by simpa
  apply (shifted_hasSum _ _ (positive m hz')).unique
  apply ((shifted_hasSum _ _ (positive m hz)).mul_left _).congr_fun
  intro n
  dsimp only [atom]; rw [←Complex.exp_add]
  obtain ⟨k,hk⟩ := hm
  have key : (π:ℂ)*Complex.I*((n:ℂ)+r/m)^2*((m:ℂ)*(z+1)) =
      ((k*n^2+n*r:ℤ):ℂ)*(2*π*Complex.I)+
      (π*Complex.I*(r:ℂ)^2/m+π*Complex.I*((n:ℂ)+r/m)^2*((m:ℂ)*z)) := by
    have nz : (m:ℂ)≠0 := by exact_mod_cast (NeZero.ne m)
    have eq : (m:ℂ)=k+k := by exact_mod_cast hk
    push_cast; field_simp; rw [eq]; ring
  rw [key,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul]

theorem phase_cast (m : ℕ) [NeZero m] (a b : ℤ) :
    BSDUnaryThetaFourier.phase m a b=ZMod.stdAddChar ((a:ZMod m)*(b:ZMod m)) := by
  rw [←Int.cast_mul,ZMod.stdAddChar_apply,ZMod.toCircle_intCast]
  unfold BSDUnaryThetaFourier.phase; congr 1; push_cast; ring

theorem orthogonal (m : ℕ) [NeZero m] (k : ℤ) :
    (∑ j : Fin m, BSDUnaryThetaFourier.phase m j.val k)=if (k:ZMod m)=0 then (m:ℂ) else 0 := by
  have e (t : ZMod m) : (∑ j : ZMod m, ZMod.stdAddChar (t*j))=if t=0 then (m:ℂ) else 0 := by
    split_ifs with ht
    · simp [ht,ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m ht)
  rw [←e]
  apply Fintype.sum_equiv (ZMod.finEquiv m).toEquiv
  intro j; rw [phase_cast,mul_comm]
  congr 2
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => exact Fin.cast_val_eq_self j

end
end BSDUnaryResidues

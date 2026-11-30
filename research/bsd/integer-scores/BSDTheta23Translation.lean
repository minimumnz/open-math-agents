import BSDTheta23Gluing
import BSDUnaryResidues

/-! Translation on the 23 shifted binary theta components. -/
namespace BSDTheta23Translation
open BSDTheta23Gluing BSDUnaryThetaFourier Complex Real
noncomputable section

private theorem phases (f : Family) (j : Fin (width f)) (k : Fin 23) :
    Complex.exp (π*Complex.I*(j.val:ℂ)^2/width f)*
      Complex.exp (π*Complex.I*(raw f j k:ℂ)^2/(23*width f))=
      ZMod.stdAddChar ((k.val:ZMod 23)^2) := by
  let c : ℤ := match f with | .principal => 6 | .other => 3
  let b : ℤ := match f with | .principal => 0 | .other => 7
  let s : ℤ := c*j.val^2 + j.val*(multiplier f:ℤ)*k.val + b*k.val^2
  have char := BSDUnaryResidues.phase_cast 23 (k.val:ℤ) (k.val:ℤ)
  simp only [Int.cast_natCast] at char
  rw [←Complex.exp_add,pow_two (k.val:ZMod 23),←char]
  unfold phase
  have eq : (π:ℂ)*Complex.I*(j.val:ℂ)^2/width f +
      π*Complex.I*(raw f j k:ℂ)^2/(23*width f) =
      (s:ℂ)*(2*π*Complex.I)+2*π*Complex.I*(k.val^2:ℕ)/23 := by
    cases f <;> dsimp [raw,width,multiplier,s,c,b] <;> push_cast <;> ring
  rw [eq,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul]; congr 1; push_cast; ring

theorem translation (f : Family) (k : Fin 23) (z : ℂ) (hz : 0<z.im) :
    series f k (z+1)=ZMod.stdAddChar ((k.val:ZMod 23)^2)*series f k z := by
  have p : Even (width f) := by cases f <;> decide
  have p' : Even (23*width f) := p.mul_left _
  unfold series; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [BSDUnaryResidues.translate _ p _ _ hz,BSDUnaryResidues.translate _ p' _ _ hz]
  push_cast
  have h := phases f j k
  linear_combination (BSDUnaryThetaFourier.component (width f) j.val z*
    BSDUnaryThetaFourier.component (23*width f) (raw f j k) z)*h

end
end BSDTheta23Translation

import BSDFermatTwistParity

/-! An explicit Eisenstein moment model of period 3|D| for both signs of the twist discriminant. -/
namespace BSDFermatTwistMomentModel
open BSDMordellPrior BSDMordellPrior.OMAJ0 BSDFermatTwistParity BSDFermatTwistCoefficients BSDEisensteinCentralModel

def weight (d : ℕ) (u v : ℤ) := if u%3=1 ∧ v%3=0 then jacobiSym (u^2-u*v+v^2) d else 0

theorem periodic (d : ℕ) : OMATW.IsPeriodic2 (3*d) (weight d) := by
  intro u v
  have cast : ((3*d:ℕ):ℤ)=3*(d:ℤ) := by push_cast; rfl
  have hx : (u+3*(d:ℤ))^2-(u+3*d)*v+v^2=(u^2-u*v+v^2)+d*(6*u+9*d-3*v) := by ring
  have hy : u^2-u*(v+3*(d:ℤ))+(v+3*d)^2=(u^2-u*v+v^2)+d*(6*v+9*d-3*u) := by ring
  have hj (n t : ℤ) : jacobiSym (n+d*t) d=jacobiSym n d := jacobiSym.mod_left' (Int.add_mul_emod_self_left ..)
  simp [weight,cast,hx,hy,hj]

noncomputable def model {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs) : Model (E D) where
  M := 3*D.natAbs
  hM := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hs.ne_zero)
  a := weight D.natAbs
  b := fun _ _ ↦ 0
  ha := periodic D.natAbs
  hb := fun _ _ ↦ ⟨rfl,rfl⟩
  coeff m := by
    rw [E,coeff hD hs ha,BSDFermatCubicCoefficients.coeff,Finset.mul_sum,leadE_latticeCoeff_eq]
    apply Finset.sum_congr rfl; intro w hw
    simp only [weight,leadE_mem_fiber.mp hw]
    split_ifs <;> ring

end BSDFermatTwistMomentModel

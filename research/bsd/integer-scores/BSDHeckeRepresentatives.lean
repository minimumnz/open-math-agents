import BSDHeckeTriangularMatrices

/-! Determinant-p representatives and change of representatives in Γ₀(N). -/
namespace BSDHeckeRepresentatives
open BSDHeckeTriangularMatrices Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]
abbrev Idx := Option (ZMod p)

def left (g : SL(2,ℤ)) (i : Idx p) : SL(2,ℤ) := ⟨transition p g i,special p g i⟩

theorem belongs {N : ℕ} (cop : N.Coprime p) (g : SL(2,ℤ)) (hg : g ∈ Gamma0 N) (i : Idx p) :
    left p g i ∈ Gamma0 N := by
  rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have lower := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (Gamma0_mem.mp hg)
  change (N:ℤ) ∣ transition p g i 1 0
  apply cop.isCoprime.dvd_of_dvd_mul_left
  change (N:ℤ) ∣ (p:ℤ)*(numerator p g i 1 0/p)
  rw [mul_comm,Int.ediv_mul_cancel (divisible p g i 1 0)]
  have h (u v : Option ℤ) : (N:ℤ)∣(rep (p:ℤ) u*g.val*adj (p:ℤ) v) 1 0 := by
    obtain ⟨t,ht⟩ := lower
    cases u <;> cases v <;> simp [rep,adj,mul_apply,vecMul,dotProduct,Fin.sum_univ_two,ht,dvd_mul_of_dvd_left,dvd_mul_of_dvd_right]
  exact h _ _

def rational (i : Idx p) : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero
  ((rep (p:ℤ) (lift p i)).map (Int.castRingHom ℚ)) (by
    rw [←RingHom.mapMatrix_apply,←RingHom.map_det,(determinant _ _).1]
    simpa using (show (p:ℚ)≠0 by exact_mod_cast (Fact.out : p.Prime).ne_zero))

def realMatrix (i : Idx p) : GL (Fin 2) ℝ := (rational p i).map (Rat.castHom ℝ)

theorem matrix (i : Idx p) : (realMatrix p i).val=(rep (p:ℤ) (lift p i)).map (Int.castRingHom ℝ) := by
  ext a b
  let n : ℤ := rep (p:ℤ) (lift p i) a b
  change ((n:ℚ):ℝ)=(n:ℝ)
  simp

theorem positive (i : Idx p) : 0<(realMatrix p i).det.val := by
  change 0 < (realMatrix p i).val.det
  rw [matrix,←RingHom.mapMatrix_apply,←RingHom.map_det,(determinant _ _).1]
  simpa using (show (0:ℝ)<p by exact_mod_cast (Fact.out : p.Prime).pos)

theorem intertwines (g : SL(2,ℤ)) (i : Idx p) :
    realMatrix p i * mapGL ℝ g = mapGL ℝ (left p g i) * realMatrix p (direction p g i) := by
  apply Units.ext
  change (realMatrix p i).val*g.val.map (Int.castRingHom ℝ)=
    (transition p g i).map (Int.castRingHom ℝ)*(realMatrix p _).val
  rw [matrix,matrix]
  simpa only [map_mul,RingHom.mapMatrix_apply] using congrArg ((Int.castRingHom ℝ).mapMatrix) (factor p g i).symm

end
end BSDHeckeRepresentatives

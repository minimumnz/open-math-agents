import BSDHeckeModularForm

/-! When p is one modulo N, each Hecke representative over a rational cusp
returns to the same cusp of Γ₀(N), up to an integral translation. -/
namespace BSDHeckeCuspRepresentatives
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open BSDHeckeRepresentatives BSDHeckeTriangularMatrices
open scoped MatrixGroups ModularForm
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def offset (i : Idx p) : ℤ := i.elim 0 fun r ↦ r.val
def shift (i : Idx p) : SL(2,ℤ) := ModularGroup.T ^ offset p i

private theorem reduce_rep {N : ℕ} (h : (p:ZMod N)=1) (i : Idx p) :
    (Int.castRingHom (ZMod N)).mapMatrix (rep (p:ℤ) (lift p i))=
      (Int.castRingHom (ZMod N)).mapMatrix (shift p i).val := by
  cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [shift,offset,ModularGroup.coe_T_zpow,lift,rep,h,RingHom.mapMatrix_apply]

def correction (g : SL(2,ℤ)) (i : Idx p) : SL(2,ℤ) :=
  left p g i * shift p (direction p g i) * g⁻¹

theorem belongs {N : ℕ} (hp : (p:ZMod N)=1) (g : SL(2,ℤ)) (i : Idx p) :
    correction p g i∈Gamma0 N := by
  let φ : SL(2,ℤ) →* SL(2,ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))
  have eq : φ (left p g i)*φ (shift p (direction p g i))=φ (shift p i)*φ g := by
    apply Subtype.ext
    have h := congrArg ((Int.castRingHom (ZMod N)).mapMatrix) (factor p g i)
    rw [map_mul,map_mul,reduce_rep p hp,reduce_rep p hp] at h
    exact h
  have e : φ (correction p g i)=φ (shift p i) := by rw [correction,map_mul,map_mul,eq,map_inv,mul_inv_cancel_right]
  have c := congrArg (fun A : SL(2,ZMod N) ↦ A 1 0) e
  rw [Gamma0_mem]
  change ((correction p g i 1 0:ℤ):ZMod N)=((shift p i 1 0:ℤ):ZMod N) at c
  rw [c]; simp [shift,ModularGroup.coe_T_zpow]

theorem rearrange (g : SL(2,ℤ)) (i : Idx p) :
    left p g i=correction p g i*g*(shift p (direction p g i))⁻¹ := by simp [correction,mul_assoc]

end
end BSDHeckeCuspRepresentatives

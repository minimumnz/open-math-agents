import BSDBinaryHolomorphic
import BSDThetaProducts

/-! A change from z to dz multiplies the integral binary quadratic form by d. -/
namespace BSDBinaryThetaDilation
open BSDBinaryTheta BSDBinaryRepresentations BSDThetaProducts BSDBinaryHolomorphic
open UpperHalfPlane Function Complex
noncomputable section

private theorem value_dilate (d : ℕ) (F : Form) (p : ℤ × ℤ) :
    value (dilate d F) p=(d:ℤ)*value F p := by simp [value,dilate]; ring

theorem at_multiple (d : ℕ) (hd : 0<d) (F : Form) (rf : Reduced F) (n : ℕ) :
    rep (dilate d F) (d*n)=rep F n := by
  unfold rep; congr 1; ext p
  rw [mem_shell _ (reduced_dilate hd rf),mem_shell _ rf,value_dilate,Nat.cast_mul]
  exact mul_right_inj' (by exact_mod_cast hd.ne' : (d:ℤ)≠0)

theorem off_multiple (d : ℕ) (hd : 0<d) (F : Form) (rf : Reduced F) (n : ℕ) (hn : ¬d∣n) :
    rep (dilate d F) n=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp; apply hn
  have h := (mem_shell _ (reduced_dilate hd rf) _ _).mp hp
  rw [value_dilate] at h
  exact_mod_cast (show (d:ℤ)∣(n:ℤ) from ⟨_,h.symm⟩)

theorem theta_scaled (d : ℕ) (hd : 0<d) (F : Form) (rf : Reduced F) (z w : ℍ)
    (hw : (w:ℂ)=(d:ℂ)*z) : theta (dilate d F) z=theta F w := by
  let Q := Periodic.qParam 1
  have eq : Q w=Q z^d := by
    dsimp [Q,Periodic.qParam]; rw [hw,←Complex.exp_nat_mul]; congr 1; ring
  apply HasSum.unique (hasSum (dilate d F) z)
  apply (Function.Injective.hasSum_iff (f:=fun k : ℕ ↦ (rep (dilate d F) k:ℂ) • Q z^k)
    (show Injective (fun n : ℕ ↦ d*n) from fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd h) ?_).mp
  · apply (hasSum F w).congr_fun
    intro n
    change (rep (dilate d F) (d*n):ℂ) • Q z^(d*n)=(rep F n:ℂ) • Q w^n
    rw [at_multiple d hd F rf,eq,pow_mul]
  · intro n hn
    have dv : ¬d∣n := fun ⟨a,ha⟩ ↦ hn ⟨a,ha.symm⟩
    simp [off_multiple d hd F rf n dv]

end
end BSDBinaryThetaDilation

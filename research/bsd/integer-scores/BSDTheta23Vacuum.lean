import BSDTheta23Gluing
import BSDBinaryHolomorphic
import BSDLevel92Theta

/-! The zero components of the discriminant-23 theta vectors are the original
binary theta functions with their literal lattice representation coefficients. -/
namespace BSDTheta23Vacuum
open BSDBinaryRepresentations BSDBinaryTheta BSDTheta23Gluing BSDLevel92Theta
open Complex Real Function BSDWeilTheta UpperHalfPlane
noncomputable section

def lattice : Family → Form | .principal => V | .other => U

private theorem reduced (f : Family) : Reduced (lattice f) := by
  cases f <;> norm_num [lattice,Reduced,U,V]

private def coords (f : Family) : (Fin (width f) × (ℤ × ℤ)) ≃ (ℤ × ℤ) where
  toFun p := (p.2.1-p.2.2,(Int.divModEquiv (width f)).symm (p.2.2,p.1))
  invFun p :=
    let qr := Int.divModEquiv (width f) p.2
    (qr.2,(p.1+qr.1,qr.1))
  left_inv := by
    rintro ⟨j,n,k⟩
    dsimp only
    rw [Equiv.apply_symm_apply]; simp
  right_inv := by
    rintro ⟨x,y⟩
    dsimp only; rw [Prod.mk.eta,Equiv.symm_apply_apply]; simp

private def degree (f : Family) (p : ℤ × ℤ) := (BSDBinaryTheta.value (lattice f) p).toNat
private theorem cast_degree (f : Family) (p : ℤ × ℤ) :
    ((degree f p:ℕ):ℤ)=BSDBinaryTheta.value (lattice f) p := by
  apply Int.toNat_of_nonneg
  have h := coercive (lattice f) (reduced f) p
  nlinarith [sq_nonneg p.1,sq_nonneg p.2]

private def term (f : Family) (z : ℂ) (p : ℤ × ℤ) :=
  Complex.exp (2*π*Complex.I*(degree f p)*z)

private theorem atom_pair (f : Family) (z : ℂ) (j : Fin (width f)) (n k : ℤ) :
    term f z (coords f (j,n,k))=
      atom ((j.val:ℂ)/width f) (width f*z) n*
      atom ((raw f j 0:ℂ)/(23*width f)) ((23*width f)*z) k := by
  have eq : ((degree f (coords f (j,n,k)):ℕ):ℂ)=(BSDBinaryTheta.value (lattice f) (coords f (j,n,k)):ℂ) := by
    exact_mod_cast cast_degree f (coords f (j,n,k))
  unfold term atom; rw [eq,←Complex.exp_add]
  congr 1
  change 2*π*Complex.I*(BSDBinaryTheta.value (lattice f) (n-k,k*(width f)+(j.val:ℤ)):ℤ)*z=_
  cases f <;> dsimp [lattice,BSDBinaryTheta.value,U,V,raw,width,multiplier] <;> push_cast <;> ring

private theorem lattice_sum (f : Family) (z : ℂ) (hz : 0<z.im) :
    HasSum (term f z) (series f 0 z) := by
  let h := fun p : Fin (width f) × (ℤ × ℤ) ↦ term f z (coords f p)
  let out := fun j : Fin (width f) ↦ BSDUnaryThetaFourier.component (width f) j.val z*
    BSDUnaryThetaFourier.component (23*width f) (raw f j 0) z
  have pos (m : ℕ) [NeZero m] : 0<((m:ℂ)*z).im := by
    simpa [Complex.mul_im] using mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m) : 0<(m:ℝ)) hz
  have row (j : Fin (width f)) : HasSum (fun p : ℤ × ℤ ↦ h (j,p)) (out j) := by
    have a := shifted_hasSum ((j.val:ℂ)/width f) _ (pos (width f))
    have b := shifted_hasSum ((raw f j 0:ℂ)/(23*width f)) _ (pos (23*width f))
    have both := (a.mul b (summable_mul_of_summable_norm a.summable.norm b.summable.norm)).congr_fun
      (g:=fun p : ℤ × ℤ ↦ h (j,p)) (fun ⟨n,k⟩ ↦ by simpa only [Nat.cast_mul,Nat.cast_ofNat] using atom_pair f z j n k)
    simpa only [out,BSDUnaryThetaFourier.component,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat] using both
  have sm : Summable h := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun p ↦ norm_nonneg (h p))).mpr
    exact ⟨fun j ↦ (row j).summable.norm,(hasSum_fintype _).summable⟩
  apply (coords f).hasSum_iff.mp
  have eq := (sm.hasSum.prod_fiberwise row).unique (hasSum_fintype out)
  change HasSum h (∑ j, out j)
  rw [←eq]; exact sm.hasSum

theorem vacuum (f : Family) (z : ℍ) : series f 0 z = BSDBinaryHolomorphic.theta (lattice f) z := by
  apply HasSum.unique _ (BSDBinaryHolomorphic.hasSum (lattice f) z)
  apply ((lattice_sum f z z.im_pos).tsum_fiberwise (degree f)).congr_fun
  intro n
  rw [tsum_subtype,tsum_eq_sum (s:=shell (lattice f) n) (fun p hp ↦ ?_)]
  · symm
    calc
      _ = ∑ _p ∈ shell (lattice f) n, Periodic.qParam 1 z^n := by
        apply Finset.sum_congr rfl; intro p hp
        have hh := (mem_shell _ (reduced f) n p).mp hp
        have dn : degree f p=n := by rw [degree,hh,Int.toNat_natCast]
        rw [Set.indicator_of_mem (by simpa using dn : p∈(degree f) ⁻¹' {n})]
        simp [term,dn,Periodic.qParam,←Complex.exp_nat_mul]; congr 1; ring
      _ = _ := by simp [rep,nsmul_eq_mul,smul_eq_mul]
  · apply Set.indicator_of_notMem
    intro eq
    apply hp; apply (mem_shell _ (reduced f) n p).mpr
    have dn : degree f p=n := eq
    rw [←cast_degree,dn]

end
end BSDTheta23Vacuum

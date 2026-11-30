import BSDTheta23Gluing
import BSDUnaryResidues

/-! Poisson inversion on all 23 components of the two binary theta series. -/
namespace BSDTheta23Inversion
open BSDTheta23Gluing BSDUnaryResidues BSDUnaryThetaFourier Complex Real
noncomputable section

private theorem split_phase (f : Family) (k : Fin 23) (j x : Fin (width f)) (y : Fin (23*width f)) :
    phase (width f) j.val x.val*phase (23*width f) (raw f j k) y.val =
    phase (width f) j.val (x.val+y.val)*phase 23 (multiplier f*k.val) y.val := by
  unfold phase raw; rw [←Complex.exp_add,←Complex.exp_add]; congr 1
  push_cast; have nz : (width f:ℂ)≠0 := by exact_mod_cast (NeZero.ne (width f))
  field_simp; ring

private theorem fiber_phase (f : Family) (k l : Fin 23) (x : Fin (width f)) :
    phase 23 (multiplier f*k.val) (index f x l).val =
    ZMod.stdAddChar ((2:ZMod 23)*(k.val:ZMod 23)*(l.val:ZMod 23)) := by
  rw [phase_cast]
  have h := phase_index f x l
  push_cast at h ⊢
  congr 1; linear_combination (k.val:ZMod 23)*h

theorem contraction (f : Family) (k : Fin 23) (a : Fin (width f) → ℂ) (b : Fin (23*width f) → ℂ) :
    (∑ j : Fin (width f), (∑ x : Fin (width f), phase (width f) j.val x.val*a x)*
      ∑ y : Fin (23*width f), phase (23*width f) (raw f j k) y.val*b y)=
    (width f:ℂ)*∑ l : Fin 23, ZMod.stdAddChar ((2:ZMod 23)*(k.val:ZMod 23)*(l.val:ZMod 23))*
      ∑ x : Fin (width f), a x*b (index f x l) := by
  let g (x : Fin (width f)) (y : Fin (23*width f)) :=
    phase 23 (multiplier f*k.val) y.val*(a x*b y)
  have term (j x : Fin (width f)) (y : Fin (23*width f)) :
      phase (width f) j.val x.val*a x*(phase (23*width f) (raw f j k) y.val*b y)=
      phase (width f) j.val (x.val+y.val)*g x y := by
    dsimp [g]; linear_combination (a x*b y)*(split_phase f k j x y)
  simp_rw [Finset.sum_mul_sum,term]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2,x]; rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,orthogonal,ite_mul,zero_mul]
  have cond (x : Fin (width f)) (y : Fin (23*width f)) :
      (if ((x.val+y.val:ℕ):ZMod (width f))=0 then (width f:ℂ)*g x y else 0)=
      (width f:ℂ)*(if ((x.val+y.val:ℕ):ZMod (width f))=0 then g x y else 0) := by split_ifs <;> simp
  simp only [Int.cast_natCast,←Nat.cast_add]
  have inner (x : Fin (width f)) :
      (∑ y : Fin (23*width f), if ((x.val+y.val:ℕ):ZMod (width f))=0 then (width f:ℂ)*g x y else 0)=
      (width f:ℂ)*∑ l : Fin 23, g x (index f x l) := by
    simp_rw [cond]; rw [←Finset.mul_sum,sum_fiber]
  simp_rw [inner]
  rw [←Finset.mul_sum,Finset.sum_comm]
  simp only [Finset.mul_sum,g,fiber_phase]

private theorem root_product (m : ℕ) [NeZero m] (z : ℂ) (hz : 0<z.im) :
    (-Complex.I*(z/m))^(1/2:ℂ)*(-Complex.I*(z/(23*m)))^(1/2:ℂ)*(m:ℂ) =
      -Complex.I*z/(Real.sqrt 23:ℝ) := by
  let u := -Complex.I*(z/m)
  have nz : z≠0 := by intro h; simp [h] at hz
  have hm : (m:ℂ)≠0 := by exact_mod_cast (NeZero.ne m)
  have hu : u≠0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (div_ne_zero nz hm)
  let r : ℝ := (23:ℝ)⁻¹
  have hr : 0<r := by norm_num [r]
  have cp : (u*(r:ℂ))^(1/2:ℂ) = u^(1/2:ℂ)*((r:ℂ)^(1/2:ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hu (Complex.ofReal_ne_zero.mpr hr.ne')),
      Complex.log_mul_ofReal r hr u hu,add_mul,Complex.exp_add,
      Complex.cpow_def_of_ne_zero hu,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')]
    rw [Complex.ofReal_log hr.le,mul_comm]
  have sr : (r:ℂ)^(1/2:ℂ)=((Real.sqrt 23:ℝ):ℂ)⁻¹ := by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,←Complex.ofReal_cpow hr.le,←Real.sqrt_eq_rpow]
    simp [r,Real.sqrt_inv]
  rw [show -Complex.I*(z/(23*m))=u*(r:ℂ) by dsimp [u,r]; push_cast; ring,cp,sr]
  change u^(1/2:ℂ)*(u^(1/2:ℂ)*_)*_=_
  rw [←mul_assoc,←sq,←Complex.cpow_mul_nat]; norm_num
  dsimp [u]; field_simp

theorem inversion (f : Family) (k : Fin 23) (z : ℂ) (hz : 0<z.im) :
    series f k (-1/z) = (-Complex.I*z/(Real.sqrt 23:ℝ))*
      ∑ l : Fin 23, ZMod.stdAddChar ((2:ZMod 23)*(k.val:ZMod 23)*(l.val:ZMod 23))*series f l z := by
  unfold series
  simp_rw [BSDUnaryThetaFourier.inversion _ _ z hz]
  have reorder (a b c d : ℂ) : a*b*(c*d)=(a*c)*(b*d) := by ring
  simp_rw [reorder,←Finset.mul_sum]
  rw [contraction,←mul_assoc]
  simp only [Nat.cast_mul,Nat.cast_ofNat] at *
  rw [root_product _ z hz]
  congr 1
  apply Finset.sum_congr rfl; intro l _
  congr 1
  apply Finset.sum_congr rfl; intro x _
  have e := index_mod (23*width f) (raw f x l) z hz
  simpa [index,Int.natCast_mod] using congrArg (fun c ↦ component (width f) x.val z*c) e

end
end BSDTheta23Inversion

import BSDDiscriminant23Forms
import Mathlib

/-! The norms of integers of the quadratic field of discriminant −23 are exactly
the values of x²+xy+6y². -/
namespace BSDDiscriminant23Quadratic
open Polynomial NumberField BSDBinaryTheta BSDLevel92Theta BSDDiscriminant23Forms
open scoped NumberField Matrix
noncomputable section

abbrev K := QuadraticAlgebra ℚ (-6) 1
instance : Fact (∀ r : ℚ, r^2 ≠ -6+1*r) := ⟨fun r h ↦ by nlinarith [sq_nonneg (2*r-1)]⟩
instance : NumberField K := { to_finiteDimensional := .of_basis (QuadraticAlgebra.basis (-6) 1) }

def w : K := ⟨0,1⟩
theorem w_eq : w^2-w+6=0 := by
  have h : (6:K)=⟨6,0⟩ := rfl
  rw [h]; ext <;> norm_num [w,pow_two]

def wi : 𝓞 K := ⟨w,⟨X^2+(-X+6),by apply Polynomial.monic_X_pow_add; compute_degree; norm_num,by
  simp only [Polynomial.eval₂_add,Polynomial.eval₂_pow,Polynomial.eval₂_neg,Polynomial.eval₂_X,Polynomial.eval₂_ofNat]
  linear_combination w_eq⟩⟩

private abbrev B := QuadraticAlgebra.basis (-6:ℚ) 1
private theorem matrix (x : K) : Algebra.leftMulMatrix B x= !![x.re,-6*x.im;x.im,x.re+x.im] := by
  have b (i : Fin 2) : B i=![1,w] i := by
    apply (QuadraticAlgebra.linearEquivTuple (-6:ℚ) 1).injective
    fin_cases i <;> ext j <;> fin_cases j <;> simp [B,QuadraticAlgebra.basis,w] <;> rfl
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul,b]
  fin_cases i <;> fin_cases j <;> simp [B,w]

theorem trace (x : K) : Algebra.trace ℚ K x=2*x.re+x.im := by
  rw [Algebra.trace_eq_matrix_trace B,matrix]; simp; ring

theorem norm (x : K) : Algebra.norm ℚ x=x.re^2+x.re*x.im+6*x.im^2 := by
  rw [Algebra.norm_eq_matrix_det B,matrix,Matrix.det_fin_two]; simp; ring

theorem coordinates (a : 𝓞 K) : ∃ x y : ℤ, (a:K).re=x ∧ (a:K).im=y := by
  let t := Algebra.trace ℤ (𝓞 K) a
  let s := Algebra.trace ℤ (𝓞 K) (wi*a)
  let n := Algebra.norm ℤ a
  have et : (t:ℚ)=2*(a:K).re+(a:K).im := (Algebra.coe_trace_int a).trans (trace _)
  have es : (s:ℚ)=(a:K).re-11*(a:K).im := by
    change ((Algebra.trace ℤ (𝓞 K) (wi*a):ℤ):ℚ)=_
    rw [Algebra.coe_trace_int,trace]
    change 2*(w*(a:K)).re+(w*(a:K)).im=_
    simp [w]; ring
  have en : (n:ℚ)=(a:K).re^2+(a:K).re*(a:K).im+6*(a:K).im^2 := (Algebra.coe_norm_int a).trans (norm _)
  have eq : (t-2*s)^2=23*(4*n-t^2) := by
    apply Int.cast_injective (α:=ℚ); push_cast; rw [et,es,en]; ring
  have dv : (23:ℤ)∣t-2*s := (show Prime (23:ℤ) by norm_num).dvd_of_dvd_pow (show (23:ℤ)∣(t-2*s)^2 from ⟨_,eq⟩)
  obtain ⟨y,hy⟩ := dv
  have cast := congrArg (Int.castRingHom ℚ) hy
  change ((t-2*s:ℤ):ℚ)=((23*y:ℤ):ℚ) at cast
  push_cast at cast
  refine ⟨s+11*y,y,?_,?_⟩ <;> push_cast <;> linarith

theorem represents_norm (a : 𝓞 K) : Represents V (Algebra.norm ℤ a).natAbs := by
  obtain ⟨x,y,hx,hy⟩ := coordinates a
  have e := (Algebra.coe_norm_int a).trans (norm _)
  rw [hx,hy] at e
  have q : Algebra.norm ℤ a=x^2+x*y+6*y^2 := by exact_mod_cast e
  have pos : 0≤Algebra.norm ℤ a := by rw [q]; nlinarith [sq_nonneg (2*x+y),sq_nonneg y]
  exact ⟨(x,y),by rw [Int.natCast_natAbs,abs_of_nonneg pos,q]; dsimp [value,V]; ring⟩

end
end BSDDiscriminant23Quadratic

import BSDShortCubicField
import BSDShortIntegralPoints

/-! The integral cubic generator, its discriminant, and the square norm of the
numerator in two-descent on any integral short Weierstrass equation with irreducible cubic. -/
namespace BSDShortCubicIntegers
open BSDShortCubicField Polynomial NumberField
open scoped NumberField Matrix
noncomputable section
variable (A B : ℤ) [Fact (Irreducible (f A B))]
abbrev F := K (A:ℚ) (B:ℚ)
abbrev R := 𝓞 (F A B)

def root : R A B :=
  ⟨θ A B,⟨X^3+(C A*X+C B),by apply monic_X_pow_add; compute_degree; norm_num,
    by
      simp only [eval₂_add,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
      have h := root_eq (A:ℚ) (B:ℚ); push_cast at h; linear_combination h⟩⟩

def elt (r s t : ℚ) : F A B := (r:F A B)+s*θ A B+t*(θ A B)^2

private theorem repr (r s t : ℚ) (i : Fin 3) :
    (basis A B).repr (elt A B r s t) i=![r,s,t] i := by
  have h : elt A B r s t=r • basis A B 0+s • basis A B 1+t • basis A B 2 := by
    simp [elt,basis_pow,Algebra.smul_def]
  rw [h]; fin_cases i <;> simp [Module.Basis.repr_self]

private theorem mul_root (r s t : ℚ) : elt A B r s t*θ A B=elt A B (-B*t) (r-A*t) s := by
  have h := root_eq (A:ℚ) (B:ℚ); push_cast at h; unfold elt; push_cast; linear_combination (t:F A B)*h

private theorem matrix (r s t : ℚ) : Algebra.leftMulMatrix (basis A B) (elt A B r s t)=
    !![r,-B*t,-B*s;s,r-A*t,-B*t-A*s;t,s,r-A*t] := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul,basis_pow]
  fin_cases j
  · simp only [pow_zero,mul_one,repr]; fin_cases i <;> rfl
  · change (basis A B).repr (_*θ A B^1) i=_
    rw [pow_one,mul_root,repr]; fin_cases i <;> rfl
  · change (basis A B).repr (_*θ A B^2) i=_
    rw [pow_two,←mul_assoc,mul_root,mul_root,repr]; fin_cases i <;> rfl

theorem trace (r s t : ℚ) : Algebra.trace ℚ (F A B) (elt A B r s t)=3*r-2*A*t := by
  rw [Algebra.trace_eq_matrix_trace (basis A B),matrix]; simp; ring

theorem norm (m n : ℤ) : Algebra.norm ℤ ((m:R A B)-n*root A B)=m^3+A*m*n^2+B*n^3 := by
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int]
  have e : ((algebraMap (R A B) (F A B)) ((m:R A B)-n*root A B))=elt A B m (-n) 0 := by
    simp only [map_sub,map_mul,map_intCast]
    change (m:F A B)-n*θ A B=_
    unfold elt; push_cast; ring
  change Algebra.norm ℚ ((algebraMap (R A B) (F A B)) _) = _
  rw [e,Algebra.norm_eq_matrix_det (basis A B),matrix,Matrix.det_fin_three]
  simp; ring

def delta := -4*A^3-27*B^2

theorem power_discr : Algebra.discr ℤ (fun i : Fin 3 ↦ (root A B)^i.val)=delta A B := by
  let v := fun i : Fin 3 ↦ (root A B)^i.val
  have T (i j : Fin 3) : ((Algebra.traceMatrix ℤ v i j:ℤ):ℚ)=
      Algebra.trace ℚ (F A B) ((θ A B)^i.val*(θ A B)^j.val) := by
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,Algebra.coe_trace_int]
    rfl
  have mat : (Algebra.traceMatrix ℤ v).map (Int.castRingHom ℚ)=
      !![3,0,-2*(A:ℚ);0,-2*A,-3*B;-2*A,-3*B,2*A^2] := by
    have h0 : (1:F A B)=elt A B 1 0 0 := by simp [elt]
    have h1 : θ A B=elt A B 0 1 0 := by simp [elt]
    have h2 : θ A B^2=elt A B 0 0 1 := by simp [elt]
    ext i j
    rw [Matrix.map_apply]; change ((Algebra.traceMatrix ℤ v i j:ℤ):ℚ)=_
    rw [T]; fin_cases i <;> fin_cases j <;> norm_num
    all_goals first
      | solve | rw [h0,trace]; ring
              | rw [h1,trace]; ring
              | rw [←pow_two,h2,trace]; ring
              | rw [h2,trace]; ring
              | rw [mul_comm,h2,mul_root,trace]; ring
              | rw [h2,mul_root,trace]; ring
              | rw [show θ A B^2*θ A B^2=elt A B 0 0 1*θ A B*θ A B by rw [←h2]; ring,mul_root,mul_root,trace]; ring
  apply Int.cast_injective (α:=ℚ)
  change (Int.castRingHom ℚ) (Algebra.traceMatrix ℤ v).det=_
  rw [RingHom.map_det]; change ((Algebra.traceMatrix ℤ v).map (Int.castRingHom ℚ)).det=_
  rw [mat,Matrix.det_fin_three]; simp [delta]; ring

theorem point_norm {x y : ℚ} (h : y^2=x^3+A*x+B) :
    Algebra.norm ℤ ((x.num:R A B)-x.den*root A B)=y.num^2 := by
  obtain ⟨n,_,hx,_,_,hy⟩ := BSDShortIntegralPoints.primitive h
  have H := norm A B x.num (x.den:ℤ)
  rw [Int.cast_natCast] at H
  rw [H,hx,hy]; push_cast; ring

end
end BSDShortCubicIntegers

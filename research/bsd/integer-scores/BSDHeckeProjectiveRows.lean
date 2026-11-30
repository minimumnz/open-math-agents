import Mathlib

/-! Right multiplication permutes the row lines of the determinant-p
upper triangular representatives used in the level-prime Hecke operator. -/
namespace BSDHeckeProjectiveRows
open Matrix
open scoped MatrixGroups
variable {K : Type*} [Field K] [DecidableEq K]
private def row : Option K → K × K
  | none => (0,1)
  | some x => (1,x)

private def label (v : K × K) : Option K := if v.1=0 then none else some (v.2/v.1)

private def act (g : SL(2,K)) (v : K × K) : K × K :=
  (v.1*g 0 0+v.2*g 1 0, v.1*g 0 1+v.2*g 1 1)

omit [DecidableEq K] in
private theorem act_mul (g h : SL(2,K)) (v : K × K) :
    act h (act g v)=act (g*h) v := by
  ext <;> simp [act,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

omit [DecidableEq K] in
private theorem act_one (v : K × K) : act 1 v=v := by
  ext <;> simp [act]

omit [DecidableEq K] in
private theorem nonzero (g : SL(2,K)) (i : Option K) : act g (row i)≠(0,0) := by
  intro h
  have q := congrArg (act g⁻¹) h
  rw [act_mul,mul_inv_cancel,act_one] at q
  cases i <;> simp [row,act] at q

private theorem label_row (i : Option K) : label (row i)=i := by cases i <;> simp [label,row]

private theorem normalize (g : SL(2,K)) (v : K × K) (hv : v≠(0,0)) :
    label (act g (row (label v)))=label (act g v) := by
  obtain ⟨x,y⟩ := v
  by_cases hx : x=0
  · subst x
    have hy : y≠0 := by intro h; exact hv (by simp [h])
    by_cases hc : g 1 0=0 <;> simp [label,row,act,hc,hy,div_eq_mul_inv]
    field_simp
  · have s (j : Fin 2) : g 0 j+y/x*g 1 j=(x*g 0 j+y*g 1 j)/x := by field_simp
    simp only [label,if_false,row,act,one_mul,s,div_eq_zero_iff,hx,or_false]
    split <;> simp_all [div_div_div_cancel_right₀]

def next (g : SL(2,K)) (i : Option K) := label (act g (row i))

theorem next_mul (g h : SL(2,K)) (i : Option K) :
    next h (next g i)=next (g*h) i := by
  rw [next,next,normalize h _ (nonzero g i),act_mul]; rfl

def perm (g : SL(2,K)) : Equiv.Perm (Option K) where
  toFun := next g
  invFun := next g⁻¹
  left_inv i := by rw [next_mul,mul_inv_cancel,next,act_one,label_row]
  right_inv i := by rw [next_mul,inv_mul_cancel,next,act_one,label_row]

theorem finite_row (g : SL(2,K)) (r : K) :
    perm g (some r)=if g 0 0+r*g 1 0=0 then none else some ((g 0 1+r*g 1 1)/(g 0 0+r*g 1 0)) := by
  simp [perm,next,label,act,row]

theorem infinity_row (g : SL(2,K)) :
    perm g none=if g 1 0=0 then none else some (g 1 1/g 1 0) := by
  simp [perm,next,label,act,row]

end BSDHeckeProjectiveRows

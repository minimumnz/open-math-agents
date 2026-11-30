import BSDPrimeDifferential

/-! Reciprocal coordinates at infinity recover the usual Hasse polynomial. -/
namespace BSDReciprocalCubic
open Polynomial
open scoped Polynomial

noncomputable def cubic {K : Type*} [CommRing K] (a b : K) : K[X] := X^3+C a*X+C b
noncomputable def reciprocal {K : Type*} [CommRing K] (a b : K) : K[X] := 1+C a*X^4+C b*X^6

theorem coefficient {K : Type*} [Field K] (a b : K) (m : ℕ) :
    ((reciprocal a b)^m).coeff (2*m)=((cubic a b)^m).coeff (2*m) := by
  let f := cubic a b
  have deg : f.natDegree≤3 := by dsimp [f,cubic]; compute_degree
  have r : reflect 3 f = 1 + C a*X^2 + C b*X^3 := by
    simp only [f,cubic,reflect_add,reflect_monomial,reflect_C_mul,reflect_C,revAt_le (by decide : 3≤3)]
    rw [show reflect 3 (X:K[X])=X^2 by simpa using (reflect_monomial (R:=K) 3 1)]
    norm_num [revAt]
  have h (k : ℕ) : reflect (3*k) (f^k)=(reflect 3 f)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,pow_succ,reflect_mul,ih,pow_succ]
      · rw [natDegree_pow]; simpa [mul_comm] using Nat.mul_le_mul_right k deg
      · exact deg
  have q : expand K 2 (reflect 3 f)=reciprocal a b := by
    rw [r]; simp [reciprocal,expand_X,expand_C]; ring
  calc
    _ = ((expand K 2) (reflect (3*m) (f^m))).coeff (2*m) := by rw [h,map_pow,q]
    _ = _ := by rw [coeff_expand_mul' (by decide : 0<2),coeff_reflect,revAt_le (by omega : m≤3*m)]
                congr 1; omega

end BSDReciprocalCubic

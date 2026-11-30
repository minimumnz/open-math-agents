import BSDHeckeProjectiveRows

/-! Integral determinant-p representatives and the congruence giving
integrality of their transition matrices. -/
namespace BSDHeckeTriangularMatrices
open Matrix BSDHeckeProjectiveRows
open scoped MatrixGroups

def rep {R : Type*} [CommRing R] (p : R) : Option R → Matrix (Fin 2) (Fin 2) R
  | none => !![p,0;0,1]
  | some r => !![1,r;0,p]

def adj {R : Type*} [CommRing R] (p : R) : Option R → Matrix (Fin 2) (Fin 2) R
  | none => !![1,0;0,p]
  | some r => !![p,-r;0,1]

theorem determinant {R : Type*} [CommRing R] (p : R) (i : Option R) :
    (rep p i).det=p ∧ (adj p i).det=p := by cases i <;> simp [rep,adj,det_fin_two]

theorem cancel {R : Type*} [CommRing R] (p : R) (i : Option R) : adj p i*rep p i=p • 1 := by
  cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [rep,adj,mul_apply,Fin.sum_univ_two]
  ring

private theorem annihilates {K : Type*} [Field K] [DecidableEq K] (a b : K) :
    ![a,b] ᵥ* adj 0 (if a=0 then none else some (b/a))=0 := by
  by_cases h : a=0
  · subst a; ext j; fin_cases j <;> simp [adj,vecMul, dotProduct,Fin.sum_univ_two]
  · ext j; fin_cases j <;> simp [adj,h,vecMul,dotProduct,Fin.sum_univ_two]
    field_simp
    ring

theorem annihilates_mod {K : Type*} [Field K] [DecidableEq K] (g : SL(2,K)) (i : Option K) :
    rep 0 i*g.val*adj 0 (perm g i)=0 := by
  cases i with
  | none =>
    rw [infinity_row]
    ext a b
    fin_cases a
    · simp [rep,mul_apply,vecMul,dotProduct,Fin.sum_univ_two]
    · have e := congrFun (annihilates (g 1 0) (g 1 1)) b
      simpa [rep,vecMul,dotProduct,mul_apply,Fin.sum_univ_two] using e
  | some r =>
    rw [finite_row]
    ext a b
    fin_cases a
    · have e := congrFun (annihilates (g 0 0+r*g 1 0) (g 0 1+r*g 1 1)) b
      simpa [rep,vecMul,dotProduct,mul_apply,Fin.sum_univ_two] using e
    · simp [rep,mul_apply,vecMul,dotProduct,Fin.sum_univ_two]


section
variable (p : ℕ) [Fact p.Prime]

def lift (i : Option (ZMod p)) : Option ℤ := i.map (fun r ↦ (r.val:ℤ))
def reduce (g : SL(2,ℤ)) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g
def direction (g : SL(2,ℤ)) (i : Option (ZMod p)) := perm (reduce p g) i
def numerator (g : SL(2,ℤ)) (i : Option (ZMod p)) :=
  rep (p:ℤ) (lift p i)*g.val*adj (p:ℤ) (lift p (direction p g i))

private theorem map_rep (i : Option (ZMod p)) :
    (rep (p:ℤ) (lift p i)).map (Int.castRingHom (ZMod p))=rep 0 i := by
  cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [lift,rep]

private theorem map_adj (i : Option (ZMod p)) :
    (adj (p:ℤ) (lift p i)).map (Int.castRingHom (ZMod p))=adj 0 i := by
  cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [lift,adj]

theorem divisible (g : SL(2,ℤ)) (i : Option (ZMod p)) (a b : Fin 2) :
    (p:ℤ)∣numerator p g i a b := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  have h : (numerator p g i).map (Int.castRingHom (ZMod p))=0 := by
    rw [numerator,←RingHom.mapMatrix_apply, map_mul,map_mul]
    simp only [RingHom.mapMatrix_apply,map_rep,map_adj]
    exact annihilates_mod (reduce p g) i
  exact congrFun (congrFun h a) b


def transition (g : SL(2,ℤ)) (i : Option (ZMod p)) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun a b ↦ numerator p g i a b / p

private theorem scaled (g : SL(2,ℤ)) (i : Option (ZMod p)) :
    (p:ℤ) • transition p g i=numerator p g i := by
  ext a b
  change (p:ℤ)*(numerator p g i a b/p)=_
  rw [mul_comm,Int.ediv_mul_cancel (divisible p g i a b)]

theorem factor (g : SL(2,ℤ)) (i : Option (ZMod p)) :
    transition p g i*rep (p:ℤ) (lift p (direction p g i))=rep (p:ℤ) (lift p i)*g.val := by
  have e := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ A*rep (p:ℤ) (lift p (direction p g i)))
    (scaled p g i)
  rw [Matrix.smul_mul,numerator,mul_assoc (rep (p:ℤ) (lift p i)*g.val),cancel,Matrix.mul_smul,Matrix.mul_one] at e
  ext a b
  exact mul_left_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p:ℤ)≠0) (congrFun (congrFun e a) b)

theorem special (g : SL(2,ℤ)) (i : Option (ZMod p)) : (transition p g i).det=1 := by
  have h := congrArg Matrix.det (factor p g i)
  simp only [Matrix.det_mul,(determinant _ _).1,g.property,mul_one] at h
  exact mul_right_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p:ℤ)≠0)
    (h.trans (one_mul _).symm)

end
end BSDHeckeTriangularMatrices

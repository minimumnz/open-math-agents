import Mathlib

/-! The finite linear algebra behind the conditional densities of the Cassels pairings. -/

namespace BSDPairingCounts

def alternating {R : Type*} [CommRing R] (u : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, u 0, u 1, u 2; -u 0, 0, u 3, u 4; -u 1, -u 3, 0, u 5; -u 2, -u 4, -u 5, 0]

def pfaffian {R : Type*} [CommRing R] (u : Fin 6 → R) : R := u 0*u 5-u 1*u 4+u 2*u 3

theorem det_eq_sq {R : Type*} [CommRing R] (u : Fin 6 → R) :
    (alternating u).det=(pfaffian u)^2 := by
  rw [Matrix.det_succ_row_zero]
  simp [alternating,pfaffian,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix,
    Fin.succAbove,Matrix.cons_val_zero,Matrix.cons_val_succ]
  ring

theorem nonsingular_count :
    ((Finset.univ : Finset (Fin 6 → ZMod 2)).filter (fun u ↦ (alternating u).det ≠ 0)).card = 28 := by
  simp_rw [det_eq_sq,ne_eq,pow_eq_zero_iff (by decide : 2 ≠ 0)]
  decide +kernel

theorem singular_nonzero_count :
    ((Finset.univ : Finset (Fin 6 → ZMod 2)).filter (fun u ↦ (alternating u).det=0 ∧ u≠0)).card = 35 := by
  simp_rw [det_eq_sq,pow_eq_zero_iff (by decide : 2 ≠ 0)]
  decide +kernel

/-- The even part of an unramified Euler factor, at z and −z. -/
theorem even_local_factor (a b z : ℂ) (ha : 1-a*z ≠ 0) (hb : 1-b*z ≠ 0)
    (ha' : 1+a*z ≠ 0) (hb' : 1+b*z ≠ 0) :
    (1/((1-a*z)*(1-b*z)) + 1/((1+a*z)*(1+b*z)))/2 =
      (1+a*b*z^2)/((1-a^2*z^2)*(1-b^2*z^2)) := by
  rw [show 1-a^2*z^2=(1-a*z)*(1+a*z) by ring,
      show 1-b^2*z^2=(1-b*z)*(1+b*z) by ring]
  rw [div_add_div _ _ (mul_ne_zero ha hb) (mul_ne_zero ha' hb'),div_div]
  apply (div_eq_div_iff (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (mul_ne_zero ha' hb')) (by norm_num))
    (mul_ne_zero (mul_ne_zero ha ha') (mul_ne_zero hb hb'))).mpr
  ring

/-- The correction for imposing local splitting on one more good prime. -/
theorem splitting_factor (a b z : ℂ) (ha : 1-a*z ≠ 0) (hb : 1-b*z ≠ 0)
    (ha' : 1+a*z ≠ 0) (hb' : 1+b*z ≠ 0) (h : 1+a*b*z^2 ≠ 0) :
    1/((1-a*z)*(1-b*z)) =
      ((1+a*b*z^2)/((1-a^2*z^2)*(1-b^2*z^2))) *
        (1+(a+b)*z/(1+a*b*z^2)) := by
  rw [show 1-a^2*z^2=(1-a*z)*(1+a*z) by ring,
      show 1-b^2*z^2=(1-b*z)*(1+b*z) by ring]
  rw [one_add_div h,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero ha hb)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ha ha') (mul_ne_zero hb hb')) h)).mpr
  ring

/-- When all m-torsion elements can be halved, each fiber of doubling on
2m-torsion is a translate of the 2-torsion. -/
theorem card_torsion_of_halving {A : Type*} [AddCommGroup A] (m : ℕ)
    (h : ∀ a : A, m • a = 0 → ∃ b, (2:ℕ) • b = a) :
    Nat.card {x : A // (2*m) • x = 0} =
      Nat.card {x : A // m • x = 0} * Nat.card {x : A // (2:ℕ) • x = 0} := by
  classical
  let half (a : {x : A // m • x = 0}) := (h a.1 a.2).choose
  have hh (a : {x : A // m • x = 0}) : (2:ℕ) • half a = a.1 := (h a.1 a.2).choose_spec
  let dbl (x : {x : A // (2*m) • x = 0}) : {x : A // m • x = 0} :=
    ⟨(2:ℕ) • x.1,by rw [← mul_smul,mul_comm]; exact x.2⟩
  let e : {x : A // (2*m) • x = 0} ≃
      {x : A // m • x = 0} × {x : A // (2:ℕ) • x = 0} := {
    toFun := fun x ↦ (dbl x, ⟨x.1-half (dbl x),by rw [nsmul_sub,hh]; exact sub_self _⟩)
    invFun := fun ⟨a,b⟩ ↦ ⟨half a+b.1,by
      rw [mul_comm, mul_smul, nsmul_add, hh, b.2, add_zero, a.2]⟩
    left_inv := fun x ↦ Subtype.ext (by dsimp; abel)
    right_inv := fun ⟨a,b⟩ ↦ by
      have he : dbl ⟨half a+b.1,by rw [mul_comm, mul_smul, nsmul_add, hh, b.2, add_zero, a.2]⟩ = a :=
        Subtype.ext (by change (2:ℕ) • (_ + _) = _; rw [nsmul_add,hh,b.2,add_zero])
      apply Prod.ext he
      apply Subtype.ext
      change half a+b.1-half (dbl _) = b.1
      rw [he]; abel }
  rw [Nat.card_congr e,Nat.card_prod]

end BSDPairingCounts

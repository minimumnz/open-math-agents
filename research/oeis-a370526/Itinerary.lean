import Path
namespace ThreeFree
open Finset OMA.S_oeis_a370526

def follows : List Letter → ℕ → ℕ → Prop
  | [], x, y => ¬3 ∣ x ∧ ¬3 ∣ y
  | l::w, x, y => (¬3 ∣ x ∧ ¬3 ∣ y) ∧ (l.1 = true ↔ ¬3 ∣ x+y) ∧
      padicValNat 3 (numerator l.1 x y) = cost l ∧
      follows w (first l.1 x y) (remove3 (numerator l.1 x y))

theorem follows_units {w x y} (hw : follows w x y) : ¬3 ∣ x ∧ ¬3 ∣ y := by
  cases w with
  | nil => exact hw
  | cons l w => exact hw.1

private theorem nil_test (x y : ℕ) :
    point 0 x y ∈ cylinder [] ↔ ¬3 ∣ x ∧ ¬3 ∣ y := by
  have cert : ∀ a b : R 0, (a,b) ∈ cylinder [] ↔ a.val%3 ≠ 0 ∧ b.val%3 ≠ 0 := by
    change ∀ a b : ZMod 3, (a,b) ∈ ({(1,1),(1,2),(2,1),(2,2)} : Finset (ZMod 3 × ZMod 3)) ↔ a.val%3 ≠ 0 ∧ b.val%3 ≠ 0
    decide +kernel
  have hz := cert (x : R 0) (y : R 0)
  simp only [ZMod.val_natCast,modulus,zero_add,pow_one,Nat.mod_mod] at hz
  exact hz.trans (by omega)

theorem cylinder_iff (w : List Letter) (x y : ℕ) :
    point (depth w) x y ∈ cylinder w ↔ follows w x y := by
  induction w generalizing x y with
  | nil => exact nil_test x y
  | cons l w ih =>
    change point (cost l+depth w) x y ∈
      ((cylinder w) ×ˢ (univ : Finset (Fin (3^cost l)))).image (lift l (depth w)) ↔ _
    rw [mem_lifts,ih]
    let z := numerator l.1 x y
    let t := first l.1 x y
    let h := 3^cost l
    have hp : 0<h := by dsimp [h]; positivity
    have dh : 3 ∣ h := by exact dvd_pow_self 3 (Nat.succ_ne_zero l.2)
    change (h ∣ z ∧ follows w t (z/h)) ↔ _
    constructor
    · rintro ⟨dv,f⟩
      have zq : z=h*(z/h) := (Nat.mul_div_cancel' dv).symm
      have hu := follows_units f
      have u0 : z/h ≠ 0 := fun e => hu.2 (e ▸ dvd_zero _)
      have val : padicValNat 3 z=cost l := by
        conv_lhs => rw [zq]
        rw [padicValNat.mul hp.ne' u0,padicValNat.eq_zero_of_not_dvd hu.2,add_zero]
        exact padicValNat.prime_pow _
      have strip : remove3 z=z/h := strip_exact hu.2 zq
      have dz := dvd_trans dh dv
      change (¬3 ∣ x ∧ ¬3 ∣ y) ∧ (l.1 = true ↔ ¬3 ∣ x+y) ∧
        padicValNat 3 z=cost l ∧ follows w t (remove3 z)
      refine ⟨?_,?_,val,strip ▸ f⟩ <;>
        cases e : l.1 <;> simp [z,t,first,numerator,e] at dz hu ⊢ <;> omega
    · intro f
      have eq := f.2.2.1
      have dv : h ∣ z := by
        change 3^cost l ∣ z
        rw [← eq]; exact pow_padicValNat_dvd
      have strip : remove3 z=z/h := by unfold remove3; rw [show padicValNat 3 z=cost l from eq]
      exact ⟨dv,strip ▸ f.2.2.2⟩

end ThreeFree

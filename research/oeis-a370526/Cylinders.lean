import OMAStatements.S_oeis_a370526

namespace ThreeFree
open Finset OMA.S_oeis_a370526

abbrev modulus (m : ℕ) := 3^(m+1)
abbrev R (m : ℕ) := ZMod (modulus m)
abbrev Point (m : ℕ) := R m × R m
/-- The actual positive division exponent is stored as k+1. -/
abbrev Letter := Bool × ℕ
def cost (l : Letter) := l.2+1
def depth : List Letter → ℕ
  | [] => 0
  | l::w => cost l + depth w

theorem expand_mod (k m : ℕ) : modulus (k+m) = 3^k * modulus m := by
  dsimp [modulus]; rw [← pow_add]; congr 1

/-- Inverse of the coordinate change (x,y) ↦ (y,x+y) or (x+y,x+2y). -/
def unshear {n : ℕ} (long : Bool) (u z : ZMod n) : ZMod n × ZMod n :=
  if long then (2*u-z,z-u) else (z-u,u)

theorem unshear_inj {n : ℕ} (long : Bool) {a b c d : ZMod n}
    (h : unshear long a b = unshear long c d) : a=c ∧ b=d := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  cases long <;> simp [unshear] at h1 h2
  · exact ⟨h2,by linear_combination h1+h2⟩
  · exact ⟨by linear_combination h1+h2,by linear_combination h1+2*h2⟩

/-- A terminal residue pair and a lift of its first coordinate determine one
initial residue pair. The second coordinate gets multiplied by the divisor. -/
def liftAt (long : Bool) (k m : ℕ) (t : Point m × Fin (3^k)) : Point (k+m) :=
  unshear long ((t.1.1.val + modulus m*t.2.val : ℕ) : R (k+m))
    ((3^k*t.1.2.val : ℕ) : R (k+m))

theorem liftAt_injective (long : Bool) (k m : ℕ) : Function.Injective (liftAt long k m) := by
  rintro ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩ eq
  have H := unshear_inj long eq
  have bound (v : R m) (t : Fin (3^k)) :
      v.val + modulus m*t.val < modulus (k+m) := by
    rw [expand_mod, Nat.mul_comm (3^k)]
    have H := Nat.mul_le_mul_left (modulus m) (show t.val+1 ≤ 3^k from t.isLt)
    rw [Nat.mul_add, Nat.mul_one] at H
    have := v.val_lt
    omega
  have lim (v : R m) : 3^k*v.val < modulus (k+m) := by
    rw [expand_mod]; exact Nat.mul_lt_mul_of_pos_left v.val_lt (by positivity)
  have h1 := congrArg ZMod.val H.1
  have h2 := congrArg ZMod.val H.2
  change ((↑(a.val+modulus m*i.val) : R (k+m))).val =
    ((↑(c.val+modulus m*j.val) : R (k+m))).val at h1
  change ((↑(3^k*b.val) : R (k+m))).val =
    ((↑(3^k*d.val) : R (k+m))).val at h2
  rw [ZMod.val_natCast_of_lt (bound a i),ZMod.val_natCast_of_lt (bound c j)] at h1
  rw [ZMod.val_natCast_of_lt (lim b),ZMod.val_natCast_of_lt (lim d)] at h2
  have ac := congrArg (· % modulus m) h1
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.val_lt,Nat.mod_eq_of_lt c.val_lt] at ac
  have ij := congrArg (· / modulus m) h1
  simp only [Nat.add_mul_div_left _ _ (by positivity : 0 < modulus m),
    Nat.div_eq_of_lt a.val_lt,Nat.div_eq_of_lt c.val_lt,zero_add] at ij
  have bd := Nat.eq_of_mul_eq_mul_left (show 0<3^k by positivity) h2
  exact Prod.ext (Prod.ext (ZMod.val_injective _ ac) (ZMod.val_injective _ bd)) (Fin.ext ij)

abbrev lift (l : Letter) (m : ℕ) := liftAt l.1 (cost l) m

theorem lift_injective (l : Letter) (m : ℕ) : Function.Injective (lift l m) :=
  liftAt_injective _ _ _

/-- Integral initial residue pairs realizing a prescribed succession of blocks. -/
def cylinder : (w : List Letter) → Finset (Point (depth w))
  | [] => {((1,1) : Point 0),(1,2),(2,1),(2,2)}
  | l::w => ((cylinder w) ×ˢ (univ : Finset (Fin (3^cost l)))).image (lift l (depth w))

theorem cylinder_card (w : List Letter) : (cylinder w).card = 4 * 3^depth w := by
  induction w with
  | nil => decide
  | cons l w ih =>
    change (((cylinder w) ×ˢ (univ : Finset (Fin (3^cost l)))).image (lift l (depth w))).card = 4 * 3^(cost l+depth w)
    rw [card_image_of_injective _ (lift_injective l _),card_product,ih,
      card_univ,Fintype.card_fin,pow_add]
    ring

theorem strip_exact {s v k : ℕ} (hv : ¬ 3 ∣ v) (eq : s=3^k*v) :
    remove3 s = v := by
  have v0 : v ≠ 0 := fun e => hv (e ▸ dvd_zero _)
  simp [eq,remove3,padicValNat.mul (by positivity : (3:ℕ)^k ≠ 0) v0,
    padicValNat.eq_zero_of_not_dvd hv, Nat.mul_div_cancel_left _ (by positivity : 0 < (3:ℕ)^k)]

end ThreeFree

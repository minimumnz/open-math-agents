import Nine

/-! Vertex deletion propagates the nine-vertex density to every larger vertex set. -/
namespace Tetrahedron
variable {V : Type*} [DecidableEq V]

theorem propagate_density {s n p q : ℕ} (hs : 3 ≤ s) (hq : 0 < q)
    (base : Bound V s (p*s.choose 3/q)) (hn : s ≤ n) : Bound V n (p*n.choose 3/q) := by
  induction n, hn using Nat.le_induction with
  | base => exact base
  | @succ n hn ih =>
    intro S F size valid
    have bound := delete_bound ih (le_trans hs hn) S F size valid
    have pos : 0 < n-2 := by omega
    have b := (Nat.le_div_iff_mul_le pos).mp bound
    have lhs := Nat.mul_le_mul_right q b
    have rhs := Nat.mul_le_mul_left (n+1) (Nat.div_mul_le_self (p*n.choose 3) q)
    have bin := Nat.choose_mul_succ_eq n 3
    rw [show n+1-3 = n-2 by omega] at bin
    apply (Nat.le_div_iff_mul_le hq).mpr
    apply Nat.le_of_mul_le_mul_right (a:=F.card*q) (b:=p*(n+1).choose 3) (c:=n-2) _ pos
    calc
      F.card*q*(n-2) = F.card*(n-2)*q := by ac_rfl
      _ ≤ _ := lhs
      _ = (n+1)*(p*n.choose 3/q*q) := by ac_rfl
      _ ≤ _ := rhs
      _ = p*(n.choose 3*(n+1)) := by ac_rfl
      _ = _ := by rw [bin]; ac_rfl

theorem nine_density {n : ℕ} (hn : 9 ≤ n) : Bound V n (9*n.choose 3/14) :=
  propagate_density (s:=9) (by decide) (by decide) nine_bound hn

#print axioms nine_density
end Tetrahedron

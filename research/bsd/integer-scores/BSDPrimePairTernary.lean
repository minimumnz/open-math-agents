import BSDPrimePairBinary

/-! Orbit counts of Tunnell's two ternary forms at pq, with p and q distinct and 3 modulo 8. -/
namespace BSDPrimePairTernary
open BSDPrimePairBinary

private abbrev Full (d n : ℕ) := {v : ℤ × ℤ × ℤ //
  v.1^2+2*(2*v.2.1)^2+2*((d:ℤ)*v.2.2)^2=n}
private abbrev Interior (d n : ℕ) := {v : ℕ × ℕ × ℕ //
  v.1^2+2*(2*v.2.1)^2+2*(d*v.2.2)^2=n ∧ v.2.1≠0 ∧ v.2.2≠0}

private def signed (b : Bool) (n : ℕ) : ℤ := if b then -(n:ℤ) else n
private lemma sq_signed (b : Bool) (n : ℕ) : (signed b n)^2=(n:ℤ)^2 := by cases b <;> simp [signed]
private lemma abs_signed (b : Bool) (n : ℕ) : (signed b n).natAbs=n := by cases b <;> simp [signed]
private lemma signed_abs (z : ℤ) : signed (decide (z<0)) z.natAbs=z := by
  simp only [signed,decide_eq_true_eq]; split <;> omega
private lemma sign_signed (b : Bool) {n : ℕ} (hn : n≠0) : decide (signed b n<0)=b := by
  cases b <;> simp [signed,Nat.pos_of_ne_zero hn]

/-- Two axes, or an interior point together with its three independent signs. -/
private abbrev Pieces (d n : ℕ) :=
  ((Bool × Bool) × (Axis 2 n ⊕ Axis d n)) ⊕ ((Bool × Bool × Bool) × Interior d n)

private def join {d n : ℕ} : Pieces d n → Full d n
  | .inl ((s,t),.inl u) => ⟨(signed s u.1.1,signed t u.1.2,0),by
      simp only [mul_zero,mul_pow,sq_signed]
      exact_mod_cast (by simpa only [mul_pow] using u.2 : u.1.1^2+2*(2^2*u.1.2^2)=n)⟩
  | .inl ((s,t),.inr u) => ⟨(signed s u.1.1,0,signed t u.1.2),by
      simp only [mul_zero,mul_pow,sq_signed]
      exact_mod_cast (by simpa only [mul_pow] using u.2 : u.1.1^2+2*(d^2*u.1.2^2)=n)⟩
  | .inr ((s,t,w),u) => ⟨(signed s u.1.1,signed t u.1.2.1,signed w u.1.2.2),by
      simp only [mul_pow,sq_signed]
      exact_mod_cast (by simpa only [mul_pow] using u.2.1 :
        u.1.1^2+2*(2^2*u.1.2.1^2)+2*(d^2*u.1.2.2^2)=n)⟩

private theorem normalized {d n : ℕ} {x y z : ℤ}
    (h : x^2+2*(2*y)^2+2*((d:ℤ)*z)^2=n) :
    x.natAbs^2+2*(2*y.natAbs)^2+2*(d*z.natAbs)^2=n := by
  zify
  simpa only [mul_pow,sq_abs] using (by simpa only [mul_pow] using h :
    x^2+2*(2^2*y^2)+2*((d:ℤ)^2*z^2)=n)

private def split {d n : ℕ} (v : Full d n) : Pieces d n :=
  let x := v.1.1
  let y := v.1.2.1
  let z := v.1.2.2
  let h := normalized v.2
  if hz : z=0 then
    .inl ((decide (x<0),decide (y<0)),.inl ⟨(x.natAbs,y.natAbs),by
      change x.natAbs^2+2*(2*y.natAbs)^2+2*(d*z.natAbs)^2=n at h
      simpa [hz] using h⟩)
  else if hy : y=0 then
    .inl ((decide (x<0),decide (z<0)),.inr ⟨(x.natAbs,z.natAbs),by
      change x.natAbs^2+2*(2*y.natAbs)^2+2*(d*z.natAbs)^2=n at h
      simpa [hy] using h⟩)
  else .inr ((decide (x<0),decide (y<0),decide (z<0)),
    ⟨(x.natAbs,y.natAbs,z.natAbs),h,by simpa using hy,by simpa using hz⟩)

private theorem x_nonzero {n x b c : ℕ} (hn : n%2=1) (h : x^2+2*b^2+2*c^2=n) : x≠0 := by
  rintro rfl; simp at h; omega

private theorem axis_nonzero {d n : ℕ} (hn : n%2=1) (hns : ∀ x : ℕ, x^2≠n)
    (r : Axis d n) : r.1.1≠0 ∧ r.1.2≠0 := by
  obtain ⟨⟨x,y⟩,h⟩ := r
  change x^2+2*(d*y)^2=n at h
  constructor
  · rintro rfl; simp at h; omega
  · rintro rfl; simp at h; exact hns x h

private theorem join_split {d n : ℕ} (v : Full d n) : join (split v)=v := by
  rcases v with ⟨⟨x,y,z⟩,h⟩
  apply Subtype.ext
  by_cases hz : z=0
  · subst z; simp [split,join,signed_abs]
  · by_cases hy : y=0
    · subst y; simp [split,join,hz,signed_abs]
    · simp [split,join,hz,hy,signed_abs]

private theorem split_join {d n : ℕ} (hn : n%2=1) (hns : ∀ x : ℕ, x^2≠n)
    (v : Pieces d n) : split (join v)=v := by
  rcases v with ⟨⟨s,t⟩,u|u⟩|⟨⟨s,t,w⟩,u⟩
  · obtain ⟨hx,hy⟩ := axis_nonzero hn hns u
    simp [split,join,abs_signed]
    exact ⟨sign_signed _ hx,sign_signed _ hy⟩
  · obtain ⟨hx,hz⟩ := axis_nonzero hn hns u
    have hz' : signed t u.1.2≠0 := fun h ↦ hz (by simpa [abs_signed] using congrArg Int.natAbs h)
    simp [split,join,hz',abs_signed]
    exact ⟨sign_signed _ hx,sign_signed _ hz⟩
  · have hx := x_nonzero hn u.2.1
    have hy : signed t u.1.2.1≠0 := fun h ↦ u.2.2.1 (by simpa [abs_signed] using congrArg Int.natAbs h)
    have hz : signed w u.1.2.2≠0 := fun h ↦ u.2.2.2 (by simpa [abs_signed] using congrArg Int.natAbs h)
    simp [split,join,hy,hz,abs_signed]
    exact ⟨sign_signed _ hx,sign_signed _ u.2.2.1,sign_signed _ u.2.2.2⟩

private theorem finiteInterior (d n : ℕ) (hd : 0<d) : Finite (Interior d n) := by
  have hb (v : Interior d n) : v.1.1<n+1 ∧ v.1.2.1<n+1 ∧ v.1.2.2<n+1 := by
    have hv := v.2.1
    have hz : v.1.2.2 ≤ d*v.1.2.2 := Nat.le_mul_of_pos_left _ hd
    have h1 := Nat.le_self_pow (by decide : 2≠0) v.1.1
    have h2 := Nat.le_self_pow (by decide : 2≠0) (2*v.1.2.1)
    have h3 := Nat.le_self_pow (by decide : 2≠0) (d*v.1.2.2)
    omega
  let f (v : Interior d n) : Fin (n+1) × Fin (n+1) × Fin (n+1) :=
    (⟨_,(hb v).1⟩,⟨_,(hb v).2.1⟩,⟨_,(hb v).2.2⟩)
  apply Finite.of_injective f
  intro v w h
  exact Subtype.ext (Prod.ext (congrArg (fun t ↦ t.1.val) h)
    (Prod.ext (congrArg (fun t ↦ t.2.1.val) h) (congrArg (fun t ↦ t.2.2.val) h)))

private theorem full_card (d n : ℕ) [NeZero d] (hn : n%2=1) (hns : ∀ x : ℕ, x^2≠n) :
    Nat.card (Full d n) = 4*(Nat.card (Axis 2 n)+Nat.card (Axis d n))+8*Nat.card (Interior d n) := by
  have := finiteInterior d n (Nat.pos_of_ne_zero (NeZero.ne d))
  let e : Pieces d n ≃ Full d n := ⟨join,split,split_join hn hns,join_split⟩
  rw [Nat.card_congr e.symm]
  simp only [Pieces,Nat.card_sum,Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool]


private def swap {n : ℕ} (u : Interior 2 n) : Interior 2 n :=
  ⟨(u.1.1,u.1.2.2,u.1.2.1),by
    constructor
    · simpa only [add_right_comm] using u.2.1
    · exact ⟨u.2.2.2,u.2.2.1⟩⟩

private theorem even_interior {n : ℕ} (hn : ∀ x y : ℕ, x^2+y^2≠n) :
    Even (Nat.card (Interior 2 n)) := by
  classical
  have := finiteInterior 2 n (by decide)
  let lt' (u : Interior 2 n) := u.1.2.1<u.1.2.2
  have distinct (u : Interior 2 n) : u.1.2.1 ≠ u.1.2.2 := by
    intro h
    apply hn u.1.1 (4*u.1.2.2)
    have H := u.2.1
    rw [h] at H
    nlinarith only [H]
  let e : {u // lt' u} ≃ {u // ¬lt' u} := {
    toFun := fun u ↦ ⟨swap u.1, (not_lt_of_gt u.2 : ¬u.1.1.2.2<u.1.1.2.1)⟩
    invFun := fun u ↦ ⟨swap u.1,lt_of_le_of_ne (le_of_not_gt u.2) (distinct u.1).symm⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr (Equiv.sumCompl lt').symm,Nat.card_sum,← Nat.card_congr e]
  exact ⟨_,rfl⟩

private abbrev Raw (d n : ℕ) := {v : ℤ × ℤ × ℤ //
  (n:ℤ) = 2*v.1^2+v.2.1^2+((2*d^2:ℕ):ℤ)*v.2.2^2}

private theorem raw_even {d n : ℕ} (hn : n%8=1) (hd : 2∣d) (u : Raw d n) : 2∣u.1.1 := by
  obtain ⟨k,rfl⟩ := hd
  obtain ⟨⟨x,y,z⟩,h⟩ := u
  change (n:ℤ)=2*x^2+y^2+((2*(2*k)^2:ℕ):ℤ)*z^2 at h
  have hh := congrArg (fun v : ℤ ↦ (v:ZMod 8)) h
  push_cast at hh
  have h8 : (n:ZMod 8)=1 := (ZMod.natCast_eq_natCast_iff' n 1 8).mpr (by simpa using hn)
  have hxy : 2*(x:ZMod 8)^2+(y:ZMod 8)^2=1 := by
    rw [← h8,hh]
    ring_nf
    rw [show (8:ZMod 8)=0 by decide,mul_zero,add_zero]
  have check : ∀ x y : ZMod 8, 2*x^2+y^2=1 → x.val%2=0 := by decide +kernel
  have hv := check _ _ hxy
  have hv' := ZMod.val_intCast (n:=8) x
  change 2∣x
  omega

private def raw_equiv {d n : ℕ} (hn : n%8=1) (hd : 2∣d) : Raw d n ≃ Full d n where
  toFun u := ⟨(u.1.2.1,u.1.1/2,u.1.2.2),by
    have hx := Int.mul_ediv_cancel' (raw_even hn hd u)
    change u.1.2.1^2 + 2*(2*(u.1.1/2))^2+2*((d:ℤ)*u.1.2.2)^2=n
    rw [hx]
    have h := u.2
    push_cast at h
    linear_combination -h⟩
  invFun u := ⟨(2*u.1.2.1,u.1.1,u.1.2.2),by
    have h := u.2
    change (n:ℤ)=2*(2*u.1.2.1)^2+u.1.1^2+((2*d^2:ℕ):ℤ)*u.1.2.2^2
    push_cast
    linear_combination -h⟩
  left_inv u := by apply Subtype.ext; exact Prod.ext (Int.mul_ediv_cancel' (raw_even hn hd u)) rfl
  right_inv u := by apply Subtype.ext; exact Prod.ext rfl (Prod.ext (by simp) rfl)

/-- Exact congruences for Tunnell's original integer-triple counts. -/
theorem counts {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hp8 : p%8=3) (hq8 : q%8=3) :
    (CongruentNumber.A (p*q)).ncard%8=4 ∧ (CongruentNumber.B (p*q)).ncard%16=0 := by
  let n := p*q
  have hn : n%8=1 := by dsimp [n]; rw [Nat.mul_mod,hp8,hq8]
  have hsq : ∀ x y : ℕ, x^2+y^2≠n := no_squares hp hq hne hp8
  have hns (x : ℕ) : x^2≠n := by simpa using hsq x 0
  obtain ⟨h2,h4⟩ := axis_counts hp hq hp8 hq8
  have ha : (CongruentNumber.A n).ncard = Nat.card (Full 4 n) :=
    Nat.card_congr (raw_equiv (d:=4) hn (by decide))
  have hb : (CongruentNumber.B n).ncard = Nat.card (Full 2 n) :=
    Nat.card_congr (raw_equiv (d:=2) hn (by decide))
  rw [full_card _ _ (by omega) hns] at ha hb
  change Nat.card (Axis 2 n)=2 at h2
  change Nat.card (Axis 4 n)=1 at h4
  obtain ⟨j,hj⟩ := even_interior hsq
  change (CongruentNumber.A n).ncard%8=4 ∧ (CongruentNumber.B n).ncard%16=0
  omega

theorem signed_count {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hp8 : p%8=3) (hq8 : q%8=3) :
    (2*((CongruentNumber.A (p*q)).ncard:ℤ)-(CongruentNumber.B (p*q)).ncard)%16=8 := by
  obtain ⟨hA,hB⟩ := counts hp hq hne hp8 hq8
  omega

theorem unequal {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hp8 : p%8=3) (hq8 : q%8=3) :
    2*(CongruentNumber.A (p*q)).ncard ≠ (CongruentNumber.B (p*q)).ncard := by
  have h := signed_count hp hq hne hp8 hq8
  omega

end BSDPrimePairTernary

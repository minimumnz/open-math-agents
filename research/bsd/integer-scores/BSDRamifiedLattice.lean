import BSDOddThetaCoefficients

/-! The ramified ideal above 23 on the two binary lattices of discriminant −23. -/
namespace BSDRamifiedLattice
open BSDBinaryTheta BSDBinaryRepresentations BSDThetaProducts BSDBinaryDissection BSDLevel92Theta
noncomputable section
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

def form (v : Bool) : Form := if v then V else U

private theorem red (v : Bool) : Reduced (form v) := by cases v <;> norm_num [form,V,U,Reduced]

private def rot (v : Bool) (p : Pair) : Pair :=
  (-(p.1+2*(form v).c*p.2), 2*(form v).a*p.1+p.2)

private theorem square_rot (v : Bool) (p : Pair) :
    rot v (rot v p)=(-23*p.1,-23*p.2) := by
  cases v <;> apply Prod.ext <;> dsimp [rot,form,U,V] <;> ring

private theorem norm_rot (v : Bool) (d : ℕ) (p : Pair) :
    value (dilate d (form v)) (rot v p)=23*value (dilate d (form v)) p := by
  cases v <;> dsimp [value,rot,form,dilate,U,V] <;> ring

private def modValue (v : Bool) (x y : ZMod 23) :=
  ((form v).a:ZMod 23)*x^2+((form v).b:ZMod 23)*x*y+((form v).c:ZMod 23)*y^2

private theorem kernel_table : ∀ (v : Bool) (x y : ZMod 23), modValue v x y=0 →
    -(x+2*((form v).c:ZMod 23)*y)=0 ∧ 2*((form v).a:ZMod 23)*x+y=0 := by decide +kernel

private theorem square_table : ∀ (v : Bool) (x y : ZMod 23), ∃ z : ZMod 23, modValue v x y=z*z := by decide +kernel

private theorem cast_value (v : Bool) (d : ℕ) (p : Pair) :
    ((value (dilate d (form v)) p:ℤ):ZMod 23)=d*modValue v p.1 p.2 := by
  unfold value dilate modValue; push_cast; ring

/-- A represented index is a square modulo 23 for each square scale. -/
theorem square_support (v : Bool) {d n : ℕ} (hd : 0<d) (sq : IsSquare (d:ZMod 23))
    (h : rep (dilate d (form v)) n ≠ 0) : IsSquare (n:ZMod 23) := by
  obtain ⟨p,hp⟩ := Finset.card_ne_zero.mp h
  have eq := (mem_shell _ (reduced_dilate hd (red v)) n p).mp hp
  have H := congrArg (Int.castRingHom (ZMod 23)) eq
  change ((value _ p:ℤ):ZMod 23)=((n:ℤ):ZMod 23) at H
  rw [cast_value] at H; push_cast at H
  rw [←H]; exact sq.mul (square_table v _ _)

private def back (v : Bool) (p : Pair) : Pair := (-(rot v p).1/23,-(rot v p).2/23)

private theorem left (v : Bool) (p : Pair) : back v (rot v p)=p := by
  unfold back; rw [square_rot]; apply Prod.ext <;> dsimp <;> omega

private theorem right (v : Bool) {d n : ℕ} (unit : (d:ZMod 23)≠0) (p : Pair)
    (hp : value (dilate d (form v)) p=(23*n:ℕ)) : rot v (back v p)=p := by
  have eq := congrArg (Int.castRingHom (ZMod 23)) hp
  change ((value _ p:ℤ):ZMod 23)=(((23*n:ℕ):ℤ):ZMod 23) at eq
  rw [cast_value] at eq; push_cast at eq
  have hz : modValue v p.1 p.2=0 := (mul_eq_zero.mp (by simpa [show (23:ZMod 23)=0 by decide] using eq)).resolve_left unit
  obtain ⟨x,y⟩ := kernel_table v _ _ hz
  have dx : (23:ℤ)∣(rot v p).1 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simpa [rot] using x)
  have dy : (23:ℤ)∣(rot v p).2 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simpa [rot] using y)
  obtain ⟨i,hi⟩ := dx; obtain ⟨j,hj⟩ := dy
  have pre : rot v p=(23*i,23*j) := Prod.ext hi hj
  have inv := square_rot v p; rw [pre] at inv
  unfold back; rw [pre]
  have m (k : ℤ) : -(23*k)/23= -k := by omega
  simp only [m]
  cases v <;> apply Prod.ext <;> dsimp [rot,form,U,V] at * <;> grind

/-- Multiplication by the square root of −23 is an integral bijection
between the shells at n and 23n. -/
theorem ramified_rep (v : Bool) {d : ℕ} (hd : 0<d) (unit : (d:ZMod 23)≠0) (n : ℕ) :
    rep (dilate d (form v)) (23*n)=rep (dilate d (form v)) n := by
  let F := dilate d (form v)
  have rf := reduced_dilate hd (red v)
  symm; refine Finset.card_bij' (s:=shell F n) (t:=shell F (23*n))
    (fun x _ ↦ rot v x) (fun x _ ↦ back v x) ?_ ?_ (fun x _ ↦ left v x) ?_
  · intro x hx; apply (mem_shell F rf _ _).mpr
    have h := (mem_shell F rf _ _).mp hx
    change value (dilate d (form v)) x=_ at h
    rw [norm_rot,h]; push_cast; ring
  · intro x hx; apply (mem_shell F rf _ _).mpr
    have h := (mem_shell F rf _ _).mp hx
    have e := norm_rot v d (back v x)
    rw [right v unit x h] at e
    dsimp [F] at *; omega
  · intro x hx; exact right v unit x ((mem_shell F rf _ _).mp hx)

end
end BSDRamifiedLattice

import BSDLogSplineCertificate

/-! Lower enclosures for the value of a signed quadratic spline at logarithmic knots. -/
namespace BSDQuadraticSpline
open BSDLogSplineCertificate

structure Bounds where
  mass : ℤ
  linear : ℤ
  value : ℤ
  valid : Bool
deriving DecidableEq, Repr

/-- Round down the product of a signed integer and the width of interval j. -/
def move (j : ℕ) (z : ℤ) := z / (if 0 ≤ z then (j+2:ℤ) else (j+1:ℤ))

def step (P j : ℕ) (a : ℤ) (r : Bounds) : Bounds :=
  let s := r.mass + (P*a)/(j+1:ℤ)
  let b := move j s
  let u := 2*move j r.linear
  let v := move j b
  ⟨s,r.linear+b,r.value+u+v,r.valid && decide (0 ≤ r.value + min 0 u + min 0 v)⟩

def run (P : ℕ) (a : ℕ → ℤ) : ℕ → Bounds
  | 0 => ⟨0,0,0,true⟩
  | j+1 => step P j (a j) (run P a j)

private theorem move_le (j : ℕ) (z : ℤ) : (move j z:ℝ) ≤ gap j*z := by
  have g := gap_bounds j
  unfold move
  split_ifs with hz
  · apply (floor_le z _ (by omega)).trans
    push_cast; rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [one_div] using g.1) (by exact_mod_cast hz)
  · apply (floor_le z _ (by omega)).trans
    push_cast; rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonpos_right (by simpa [one_div] using g.2) (by exact_mod_cast le_of_not_ge hz)

private theorem advance (a : ℕ → ℤ) (j : ℕ) {x : ℝ} (hx : node j ≤ x) :
    profile a (j+1) x = profile a j (node j) + 2*(x-node j)*linear a j +
      (x-node j)^2*mass a (j+1) := by
  have e : mass a (j+1)=mass a j+weight a j := Finset.sum_range_succ _ _
  change (∑ i ∈ Finset.range (j+1), _) = _
  rw [Finset.sum_range_succ]
  change profile a j x + _ = _
  rw [expand a j hx, max_eq_right (sub_nonneg.mpr hx),e]
  ring

private theorem mass_bound (P : ℕ) (a : ℕ → ℤ) (j : ℕ) (s : ℤ)
    (hs : (s:ℝ) ≤ P*mass a j) :
    ((s+(P*a j)/(j+1:ℤ):ℤ):ℝ) ≤ P*mass a (j+1) := by
  have f := floor_le (P*a j) (j+1) (by omega)
  push_cast at f ⊢
  rw [mass,Finset.sum_range_succ,mul_add]
  exact add_le_add hs (by simpa [weight,mul_div_assoc] using f)

private theorem bounds (P : ℕ) (a : ℕ → ℤ) (j : ℕ) :
    let r := run P a j
    (r.mass:ℝ) ≤ P*mass a j ∧ (r.linear:ℝ) ≤ P*linear a j ∧
    (r.value:ℝ) ≤ P*profile a j (node j) := by
  induction j with
  | zero => simp [run,mass,linear,profile]
  | succ j ih =>
    let r := run P a j
    let s := r.mass+(P*a j)/(j+1:ℤ)
    let b := move j s
    let h := gap j
    have h0 : 0≤h := sub_nonneg.mpr (node_mono (Nat.le_succ _))
    have sm : (s:ℝ) ≤ P*mass a (j+1) := mass_bound P a j _ ih.1
    have bm : (b:ℝ) ≤ h*(P*mass a (j+1)) :=
      (move_le j s).trans (mul_le_mul_of_nonneg_left sm h0)
    have um := (move_le j r.linear).trans (mul_le_mul_of_nonneg_left ih.2.1 h0)
    have vm := (move_le j b).trans (mul_le_mul_of_nonneg_left bm h0)
    refine ⟨sm,?_,?_⟩
    · change ((r.linear+b:ℤ):ℝ) ≤ _
      rw [Int.cast_add,linear_step]
      nlinarith only [ih.2.1,bm,show h=gap j from rfl]
    · change ((r.value+2*move j r.linear+move j b:ℤ):ℝ) ≤ _
      push_cast
      rw [advance a j (node_mono (Nat.le_succ _))]
      change _ ≤ P*(profile a j (node j)+2*h*linear a j+h^2*mass a (j+1))
      linarith only [ih.2.2,um,vm]

private theorem partial_mul {d h z b : ℝ} (d0 : 0≤d) (dh : d≤h) (hb : b≤h*z) :
    min 0 b ≤ d*z := by
  rcases le_total 0 z with hz|hz
  · exact (min_le_left _ _).trans (mul_nonneg d0 hz)
  · exact (min_le_right _ _).trans (hb.trans (mul_le_mul_of_nonpos_right dh hz))

def intervalFloor (P j : ℕ) (coef : ℤ) (r : Bounds) : ℤ :=
  let s := r.mass+(P*coef)/(j+1:ℤ)
  r.value+min 0 (2*move j r.linear)+min 0 (move j (move j s))

def floorAt (P : ℕ) (a : ℕ → ℤ) (j : ℕ) := intervalFloor P j (a j) (run P a j)

/-- A signed lower bound holds throughout each whole knot interval. -/
theorem interval_bound (P : ℕ) (a : ℕ → ℤ) (j : ℕ) {x : ℝ}
    (hx : node j≤x) (hx' : x≤node (j+1)) :
    (floorAt P a j:ℝ) ≤ P*profile a (j+1) x := by
  let r := run P a j
  let s := r.mass+(P*a j)/(j+1:ℤ)
  let b := move j s
  let d := x-node j
  have d0 : 0≤d := sub_nonneg.mpr (hx)
  have dh : d≤gap j := sub_le_sub_right hx' _
  have est := bounds P a j
  have sm := mass_bound P a j _ est.1
  have u : min 0 (2*(move j r.linear:ℝ)) ≤ d*(2*(P*linear a j)) := by
    apply partial_mul d0 dh
    have := (move_le j r.linear).trans (mul_le_mul_of_nonneg_left est.2.1 (d0.trans dh))
    linarith
  have end2 := (move_le j b).trans (mul_le_mul_of_nonneg_left
    ((move_le j s).trans (mul_le_mul_of_nonneg_left sm (d0.trans dh))) (d0.trans dh))
  have v : min 0 (move j b:ℝ) ≤ d^2*(P*mass a (j+1)) := by
    apply partial_mul (sq_nonneg _) (pow_le_pow_left₀ d0 dh 2)
    nlinarith only [end2]
  rw [advance a j hx]
  unfold floorAt intervalFloor
  push_cast
  change (r.value:ℝ)+min 0 (2*(move j r.linear:ℝ))+min 0 (move j b:ℝ) ≤
    P*(profile a j (node j)+2*d*linear a j+d^2*mass a (j+1))
  linarith only [u,v,est.2.2]

theorem earlier (a : ℕ → ℤ) {j N : ℕ} (hj : j≤N) {x : ℝ} (hx : x≤node j) :
    profile a N x=profile a j x := by
  induction N, hj using Nat.le_induction with
  | base => rfl
  | succ N h ih =>
    rw [profile,Finset.sum_range_succ,max_eq_left (sub_nonpos.mpr (hx.trans (node_mono h)))]
    simpa [profile] using ih

/-- Every point up to the last knot satisfies the certified lower bound zero. -/
theorem before {P : ℕ} (hp : 0<P) (a : ℕ → ℤ) (N : ℕ) (hv : (run P a N).valid) :
    ∀ x ≤ node N, 0 ≤ profile a N x := by
  induction N with
  | zero => simp [profile]
  | succ j ih =>
    let r := run P a j
    let s := r.mass+(P*a j)/(j+1:ℤ)
    let b := move j s
    have ok := Bool.and_eq_true_iff.mp hv
    intro x hx
    by_cases old : x ≤ node j
    · change 0 ≤ ∑ i ∈ Finset.range (j+1), _
      rw [Finset.sum_range_succ]
      simpa [profile,max_eq_left (sub_nonpos.mpr old)] using ih ok.1 x old
    have H : 0≤floorAt P a j := of_decide_eq_true ok.2
    apply nonneg_of_mul_nonneg_right (a:=(P:ℝ)) _ (by exact_mod_cast hp)
    exact (show (0:ℝ)≤floorAt P a j by exact_mod_cast H).trans
      (interval_bound P a j (le_of_not_ge old) hx)

/-- Past the cutoff, both possibly negative endpoint derivatives contribute
to a single explicit linear error in the original variable t. -/
theorem beyond_floor {P : ℕ} (hp : 0<P) (a : ℕ → ℤ) (N : ℕ) {H : ℝ} (hz : H ≤ profile a N (node N))
    {L : ℕ} (cost : 2*max 0 (-(run P a N).linear)+max 0 (-(run P a N).mass) ≤ (P:ℤ)*L)
    {t : ℝ} (ht : (N:ℝ)+1 ≤ t) :
    H-(L:ℝ)*(t/(N+1)-1) ≤ profile a N (Real.log t) := by
  let M : ℝ := N+1
  let y := t/M
  have mp : 0<M := by dsimp [M]; positivity
  have tp : 0<t := mp.trans_le ht
  have y1 : 1≤y := (one_le_div mp).mpr ht
  have iden : Real.log t-node N=Real.log y := (Real.log_div tp.ne' mp.ne').symm
  have x0 := Real.log_nonneg y1
  have hx : node N ≤ Real.log t := Real.log_le_log mp ht
  have lin := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one y1)
  have quad := BSDSecondIntegral.log_sq_le y1
  let r := run P a N
  let B : ℝ := max 0 (-(r.linear:ℝ))
  let S : ℝ := max 0 (-(r.mass:ℝ))
  have b0 : 0≤B := le_max_left _ _
  have s0 : 0≤S := le_max_left _ _
  have eb : -(P*linear a N)≤B := (neg_le_neg (bounds P a N).2.1).trans (le_max_right _ _)
  have es : -(P*mass a N)≤S := (neg_le_neg (bounds P a N).1).trans (le_max_right _ _)
  have c : 2*B+S ≤ P*(L:ℝ) := by dsimp [B,S,r]; exact_mod_cast cost
  have lb := mul_le_mul eb lin x0 b0
  have ls := mul_le_mul es quad (sq_nonneg _) s0
  have ec := mul_le_mul_of_nonneg_right c (sub_nonneg.mpr y1)
  rw [expand a N hx,iden]
  apply le_of_mul_le_mul_left (a:=(P:ℝ)) _ (by exact_mod_cast hp)
  change P*(H-(L:ℝ)*(y-1)) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) P),lb,ls,ec]

theorem beyond {P : ℕ} (hp : 0<P) (a : ℕ → ℤ) (N : ℕ) (hv : (run P a N).valid)
    {L : ℕ} (cost : 2*max 0 (-(run P a N).linear)+max 0 (-(run P a N).mass) ≤ (P:ℤ)*L)
    {t : ℝ} (ht : (N:ℝ)+1 ≤ t) :
    -(L:ℝ)*(t/(N+1)-1) ≤ profile a N (Real.log t) := by
  simpa using beyond_floor hp a N (before hp a N hv _ le_rfl) cost ht

end BSDQuadraticSpline

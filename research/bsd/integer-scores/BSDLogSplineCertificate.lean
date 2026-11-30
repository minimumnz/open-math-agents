import BSDSecondIntegral

/-! An integer certificate for positivity of a signed sum of translates of
the squared positive part. The knots are the logarithms of positive integers. -/
namespace BSDLogSplineCertificate

noncomputable def node (n : ℕ) := Real.log (n+1:ℝ)
noncomputable def gap (n : ℕ) := node (n+1)-node n

theorem node_mono : Monotone node := by
  intro i j h
  apply Real.log_le_log (by positivity); exact_mod_cast Nat.succ_le_succ h

private theorem gap_bounds (n : ℕ) : 1/(n+2:ℝ) ≤ gap n ∧ gap n ≤ 1/(n+1:ℝ) := by
  let x : ℝ := n+1
  have hx : 0< x := by dsimp [x]; positivity
  have hy : 0< x+1 := by linarith
  have g : gap n=Real.log (x+1)-Real.log x := by simp [gap,node,x,Nat.cast_add]
  rw [g]
  have l := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have u := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at l
  rw [Real.log_div hy.ne' hx.ne'] at u
  have el : x/(x+1)-1= -(1/(x+1)) := by field_simp; ring
  have eu : (x+1)/x-1=1/x := by field_simp; ring
  rw [el] at l; rw [eu] at u
  rw [show (n:ℝ)+2=x+1 by dsimp [x]; ring]
  exact ⟨by linarith, u⟩

structure State where
  slope : ℤ
  value : ℤ
  valid : Bool
deriving DecidableEq, Repr

def step (P : ℕ) (state : State) (j : ℕ) (a : ℤ) : State :=
  let slope := state.slope+(P*a)/(j+1:ℤ)
  let value := state.value + slope / (if 0≤ slope then (j+2:ℤ) else (j+1:ℤ))
  ⟨slope,value,state.valid && decide (0≤ value)⟩

def run (P : ℕ) (a : ℕ → ℤ) : ℕ → State
  | 0 => ⟨0,0,true⟩
  | j+1 => step P (run P a j) j (a j)

theorem run_congr (P : ℕ) {a b : ℕ → ℤ} (N : ℕ) (h : ∀ j<N, a j=b j) :
    run P a N=run P b N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [run,run,ih (fun j hj ↦ h j (by omega)),h N (by omega)]

theorem valid_prefix (P : ℕ) (a : ℕ → ℤ) {m n : ℕ} (h : m≤n) :
    (run P a n).valid=true → (run P a m).valid=true := by
  induction n with
  | zero => have eq : m=0 := by omega
            rw [eq]; exact id
  | succ n ih =>
    intro valid
    rcases Nat.eq_or_lt_of_le h with eq|lt
    · rwa [eq]
    · exact ih (by omega) (Bool.and_eq_true_iff.mp valid).1

noncomputable def weight (a : ℕ → ℤ) (j : ℕ) := (a j:ℝ)/(j+1:ℝ)
noncomputable def mass (a : ℕ → ℤ) (N : ℕ) := ∑ j ∈ Finset.range N, weight a j
noncomputable def linear (a : ℕ → ℤ) (N : ℕ) :=
  ∑ j ∈ Finset.range N, weight a j*(node N-node j)
noncomputable def profile (a : ℕ → ℤ) (N : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range N, weight a j*(max 0 (x-node j))^2

private theorem linear_step (a : ℕ → ℤ) (N : ℕ) :
    linear a (N+1)=linear a N+gap N*mass a (N+1) := by
  unfold linear mass
  rw [Finset.sum_range_succ,Finset.sum_range_succ,mul_add,Finset.mul_sum,add_left_comm]
  unfold gap
  calc
    _ = (∑ j ∈ Finset.range N, (weight a j*(node N-node j)+(node (N+1)-node N)*weight a j))
        + weight a N*(node (N+1)-node N) := by
      congr 1; apply Finset.sum_congr rfl; intro j _; ring
    _ = _ := by rw [Finset.sum_add_distrib]; ring

private theorem floor_le (a b : ℤ) (hb : 0< b) : ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private theorem estimates (P : ℕ) (a : ℕ → ℤ) (N : ℕ) :
    ((run P a N).slope:ℝ) ≤ P*mass a N ∧ ((run P a N).value:ℝ) ≤ P*linear a N := by
  induction N with
  | zero => simp [run,mass,linear]
  | succ j ih =>
    let r := run P a j
    let s := r.slope+(P*a j)/(j+1:ℤ)
    let b : ℤ := if 0≤ s then j+2 else j+1
    have hs : (s:ℝ) ≤ P*mass a (j+1) := by
      have H := floor_le (P*a j) (j+1) (by omega)
      push_cast at H
      dsimp [s]; push_cast
      rw [mass,Finset.sum_range_succ,mul_add]
      change _ ≤ P*mass a j+_
      apply add_le_add ih.1
      simpa only [weight,mul_div_assoc] using H
    have hb : 0< b := by dsimp [b]; split <;> omega
    have inc := floor_le s b hb
    have g := gap_bounds j
    have hl : (s:ℝ)/b ≤ gap j*s := by
      dsimp [b]; split_ifs with h
      · push_cast; rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (by simpa [one_div] using g.1) (by exact_mod_cast h)
      · push_cast; rw [div_eq_inv_mul]; exact mul_le_mul_of_nonpos_right (by simpa [one_div] using g.2) (by exact_mod_cast le_of_not_ge h)
    have hg : 0≤ gap j := sub_nonneg.mpr (node_mono (Nat.le_succ _))
    have hv := add_le_add ih.2 (inc.trans (hl.trans (mul_le_mul_of_nonneg_left hs hg)))
    refine ⟨hs,?_⟩
    change ((r.value+s/b:ℤ):ℝ) ≤ _
    rw [Int.cast_add,linear_step]
    linarith only [hv,show gap j*((P:ℝ)*mass a (j+1))=(P:ℝ)*(gap j*mass a (j+1)) by ring]

private theorem expand (a : ℕ → ℤ) (N : ℕ) {x : ℝ} (h : node N ≤ x) :
    profile a N x = profile a N (node N)+2*(x-node N)*linear a N+(x-node N)^2*mass a N := by
  unfold profile linear mass
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j hj
  have hj' := node_mono (Finset.mem_range.mp hj).le
  rw [max_eq_right (sub_nonneg.mpr (hj'.trans h)),max_eq_right (sub_nonneg.mpr hj')]
  ring

private theorem valid_nonneg {P : ℕ} (hp : 0< P) (a : ℕ → ℤ) (N : ℕ) (h : (run P a N).valid) :
    0 ≤ linear a N := by
  have vr : 0 ≤ (run P a N).value := by
    cases N with
    | zero => exact le_rfl
    | succ N => exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  exact nonneg_of_mul_nonneg_right ((by exact_mod_cast vr : (0:ℝ) ≤ (run P a N).value).trans (estimates P a N).2)
    (by exact_mod_cast hp : (0:ℝ)< P)

private theorem before {P : ℕ} (hp : 0< P) (a : ℕ → ℤ) (N : ℕ) (h : (run P a N).valid) :
    ∀ x ≤ node N, 0 ≤ profile a N x := by
  induction N with
  | zero => simp [profile]
  | succ j ih =>
    have prev : (run P a j).valid := (Bool.and_eq_true_iff.mp h).1
    intro x hx
    rw [profile,Finset.sum_range_succ]
    change 0 ≤ profile a j x+_
    by_cases old : x≤ node j
    · simpa [max_eq_left (sub_nonpos.mpr old)] using ih prev x old
    have lo := le_of_not_ge old
    rw [expand a j lo,max_eq_right (sub_nonneg.mpr lo)]
    have L := valid_nonneg hp a j prev
    have R := valid_nonneg hp a (j+1) h
    rw [linear_step] at R
    have dx := sub_nonneg.mpr lo
    have dx' : x-node j ≤ gap j := sub_le_sub_right hx _
    have up : 0 ≤ linear a j+(x-node j)*mass a (j+1) := by
      rcases le_total 0 (mass a (j+1)) with p|p
      · exact add_nonneg L (mul_nonneg dx p)
      · exact R.trans (add_le_add_right (mul_le_mul_of_nonpos_right dx' p) _)
    have hh := mul_nonneg dx (add_nonneg L up)
    have ident : mass a (j+1)=mass a j+weight a j := Finset.sum_range_succ _ _
    rw [ident] at hh
    nlinarith only [hh,ih prev (node j) le_rfl]

/-- A successful slope check makes the signed quadratic profile nonnegative on the whole real line. -/
theorem nonnegative {P : ℕ} (hp : 0< P) (a : ℕ → ℤ) (N : ℕ) (h : (run P a N).valid)
    (hs : 0≤(run P a N).slope) (x : ℝ) : 0 ≤ profile a N x := by
  by_cases hx : x≤ node N
  · exact before hp a N h x hx
  have le := le_of_not_ge hx
  rw [expand a N le]
  have m : 0≤ mass a N := nonneg_of_mul_nonneg_right
    ((by exact_mod_cast hs : (0:ℝ)≤(run P a N).slope).trans (estimates P a N).1)
    (by exact_mod_cast hp : (0:ℝ)< P)
  exact add_nonneg (add_nonneg (before hp a N h _ le_rfl)
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr le)) (valid_nonneg hp a N h))) (mul_nonneg (sq_nonneg _) m)

end BSDLogSplineCertificate

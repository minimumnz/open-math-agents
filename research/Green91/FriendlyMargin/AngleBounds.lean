import Mathlib
namespace FriendlyGaussian
open Real Set

noncomputable def atanPoly : Nat → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => atanPoly n x + (-1:ℝ)^n*x^(2*n+1)/(2*(n:ℝ)+1)

private theorem atanPoly_deriv (n : Nat) (x : ℝ) :
    HasDerivAt (atanPoly n) ((1-(-x^2)^n)/(1+x^2)) x := by
  induction n with
  | zero => simpa [atanPoly] using hasDerivAt_const x (0:ℝ)
  | succ n ih =>
    have d := ((((hasDerivAt_id x).pow (2*n+1)).const_mul ((-1:ℝ)^n)).div_const (2*(n:ℝ)+1))
    apply (ih.add d).congr_deriv
    simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,id_eq,mul_one]
    have e : (-x^2)^n=(-1:ℝ)^n*x^(2*n) := by rw [pow_mul,← mul_pow]; simp
    rw [pow_succ (-x^2) n,e]
    field_simp [show 2*(n:ℝ)+1≠0 by positivity,show 1+x^2≠0 by positivity]; ring

private theorem atanPoly_zero (n : Nat) : atanPoly n 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => change atanPoly n 0+_=0; simp [ih]

theorem atanPoly_error (n : Nat) {x : ℝ} (hx : 0≤x) :
    |arctan x-atanPoly n x| ≤ x^(2*n+1) := by
  let r (u : ℝ) := arctan u-atanPoly n u
  let d (u : ℝ) := (-u^2)^n/(1+u^2)
  have der (u : ℝ) : HasDerivAt r (d u) u := by
    apply ((hasDerivAt_arctan u).sub (atanPoly_deriv n u)).congr_deriv
    unfold d; field_simp [show 1+u^2≠0 by positivity]; ring
  have init : r 0=0 := by simp [r,atanPoly_zero]
  rcases eq_or_lt_of_le hx with rfl|pos
  · simp [atanPoly_zero]
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope r d pos
    (fun u _ => (der u).continuousAt.continuousWithinAt) (fun u _ => der u)
  rw [init,sub_zero,sub_zero,eq_div_iff pos.ne'] at h
  change |r x|≤_
  rw [← h,abs_mul,abs_of_pos pos]
  change |(-u^2)^n/(1+u^2)| * x ≤ _
  rw [abs_div,abs_pow,abs_neg,abs_of_nonneg (sq_nonneg u),abs_of_pos (by positivity : 0<1+u^2)]
  rw [← pow_mul,pow_succ x]
  apply mul_le_mul_of_nonneg_right _ pos.le
  exact (div_le_self (pow_nonneg hu.1.le (2*n)) (by nlinarith [sq_nonneg u])).trans
    (pow_le_pow_left₀ hu.1.le hu.2.le _)

private noncomputable def smallAngle (u : ℝ) :=
  if u≤1/2 then atanPoly 40 u else π/4-atanPoly 40 ((1-u)/(1+u))

/-- Argument reduction guarantees a power-series argument of at most one half,
including at a=1. -/
noncomputable def approxAngle (a : ℝ) :=
  if a≤1 then smallAngle a else π/2-smallAngle a⁻¹

theorem approxAngle_error {a : ℝ} (ha : 0≤a) : |arctan a-approxAngle a| ≤ 1/10^24 := by
  have poly {t : ℝ} (ht : 0≤t) (h : t≤1/2) : |arctan t-atanPoly 40 t| ≤ 1/10^24 :=
    (atanPoly_error 40 ht).trans ((pow_le_pow_left₀ ht h _).trans (by norm_num))
  have unit {u : ℝ} (hu : 0≤u) (hu1 : u≤1) : |arctan u-smallAngle u| ≤ 1/10^24 := by
    unfold smallAngle
    split_ifs with h
    · exact poly hu h
    let v := (1-u)/(1+u)
    have pos : 0<1+u := by linarith
    have v0 : 0≤v := div_nonneg (sub_nonneg.mpr hu1) pos.le
    have v1 : v≤1/2 := (div_le_iff₀ pos).mpr (by linarith)
    have id := arctan_add (x := 1) (y := -u) (by linarith)
    rw [arctan_one,arctan_neg] at id
    have eq : arctan v=π/4-arctan u := by simpa [v,sub_eq_add_neg] using id.symm
    calc _ = |-(arctan v-atanPoly 40 v)| := by rw [eq]; congr 1; ring
         _ ≤ _ := by rw [abs_neg]; exact poly v0 v1
  unfold approxAngle
  split_ifs with h
  · exact unit ha h
  · have pos : 0<a := by linarith
    have u := unit (inv_pos.mpr pos).le (inv_le_one_of_one_le₀ (by linarith : 1≤a))
    rw [arctan_inv_of_pos pos] at u
    calc _ = |-((π/2-arctan a)-smallAngle a⁻¹)| := by congr 1; ring
         _ ≤ _ := by rw [abs_neg]; exact u

#print axioms approxAngle_error
end FriendlyGaussian

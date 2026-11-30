import BSDEisensteinPoisson

/-! Mellin transforms and tail integrals for real theta coefficients of arbitrary linear growth. -/
namespace BSDPairedThetaSeries
open BSDMordellPrior BSDEisensteinPoisson Filter Set MeasureTheory Asymptotics
noncomputable section

def LinearBound (c : ℕ → ℝ) := ∃ K : ℝ, ∀ n : ℕ, |c n| ≤ K*n
def theta (c : ℕ → ℝ) (κ t : ℝ) : ℂ := (series c κ t : ℝ)
def damped (c : ℕ → ℝ) (κ : ℝ) : ℝ := ∑' n : ℕ, c n * Real.exp (-κ*n)/n

private theorem normalize {c : ℕ → ℝ} (h : LinearBound c) :
    ∃ (R : ℝ) (d : ℕ → ℝ), 0<R ∧ c=(fun n ↦ R*d n) ∧ ∀ n : ℕ, |d n|≤3*n := by
  obtain ⟨K,hK⟩ := h
  let R := max K 1
  have hr : 0<R := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine ⟨R,fun n ↦ c n/R,hr,funext (fun n ↦ by field_simp),?_⟩
  intro n
  rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
  have hk : K≤R := le_max_left ..
  nlinarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) n),
    hK n, mul_nonneg hr.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem linear_series (R : ℝ) (c : ℕ → ℝ) (κ t : ℝ) :
    series (fun n ↦ R*c n) κ t = R*series c κ t := by
  unfold series; rw [← tsum_mul_left]
  apply tsum_congr; intro n; ring

private theorem linear_theta (R : ℝ) (d : ℕ → ℝ) (κ : ℝ) :
    theta (fun n ↦ R*d n) κ = fun t ↦ (R:ℂ)*theta d κ t := by
  funext t; simp [theta,linear_series]

theorem regular {c : ℕ → ℝ} (hc : LinearBound c) {κ : ℝ} (hk : 0<κ) :
    ContinuousOn (theta c κ) (Ioi 0) ∧
    ∀ r : ℝ, theta c κ =O[atTop] (fun t : ℝ ↦ t^r) := by
  obtain ⟨R,d,_,rfl,hd⟩ := normalize hc
  rw [linear_theta]
  constructor
  · exact continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (OMACM8.cm8HE_continuousOn_theta hk hd))
  · intro r
    exact (OMACM8.cm8HE_theta_isBigO hk hd r).const_mul_left (R:ℂ)

theorem tail_integral {c : ℕ → ℝ} (hc : LinearBound c) {κ : ℝ} (hk : 0<κ) :
    (∫ t in Ioi (1:ℝ), theta c κ t) = ((1/κ*damped c κ : ℝ):ℂ) := by
  obtain ⟨R,d,_,rfl,hd⟩ := normalize hc
  simp only [theta,linear_series,integral_complex_ofReal,integral_const_mul]
  have h := OMACM8.cm8HE_integral_theta_eq_tsum hk hd
  change (∫ t in Ioi (1:ℝ), series d κ t) = 1/κ*damped d κ at h
  rw [h]
  have he : damped (fun n ↦ R*d n) κ = R*damped d κ := by
    unfold damped; rw [←tsum_mul_left]; apply tsum_congr; intro n; ring
  rw [he]; push_cast; ring

theorem mellin_eq {c : ℕ → ℝ} (hc : LinearBound c) {κ : ℝ} (hk : 0<κ) {s : ℂ}
    (hs : 0<s.re) (hsum : LSeriesSummable (fun n ↦ (c n:ℂ)) s) :
    mellin (theta c κ) s = Complex.Gamma s*(κ:ℂ)^(-s)*LSeries (fun n ↦ (c n:ℂ)) s := by
  obtain ⟨R,d,hR,rfl,hd⟩ := normalize hc
  have he : (fun n ↦ ((R*d n : ℝ):ℂ)) = (R:ℂ) • (fun n ↦ (d n:ℂ)) := by
    funext n; simp
  rw [he] at hsum ⊢
  have H := OMACM8.cm8HE_mellin_theta_eq hk (OMACM8.cm8HE_c_zero hd) hd hs
    (hsum.of_smul (Complex.ofReal_ne_zero.mpr hR.ne'))
  rw [linear_theta,LSeries_smul]
  change mellin (fun t ↦ (R:ℂ) • theta d κ t) s = _
  rw [mellin_const_smul]
  change (R:ℂ)*mellin (theta d κ) s = _
  change mellin (theta d κ) s = _ at H
  rw [H]; ring

end
end BSDPairedThetaSeries

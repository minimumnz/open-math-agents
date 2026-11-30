import Mathlib.Analysis.SpecificLimits.Normed

/-! Absolute error and a complete finite witness for nonvanishing of a geometrically bounded real series. -/
namespace BSDGeometricEnclosure
open Filter Set Topology
noncomputable section

def error (C q : ℝ) (H : ℕ) := C*q^H/(1-q)

theorem enclosure {f : ℕ → ℝ} {C q : ℝ} (hq : 0≤q) (h1 : q<1)
    (hf : ∀ n, |f n|≤C*q^n) (H : ℕ) :
    |(∑' n, f n) - ∑ n ∈ Finset.range H, f n| ≤ error C q H := by
  have hs : Summable f := Summable.of_norm_bounded ((summable_geometric_of_lt_one hq h1).mul_left C)
    (fun n ↦ by simpa only [Real.norm_eq_abs] using hf n)
  rw [← hs.sum_add_tsum_nat_add H, add_sub_cancel_left]
  have he := tsum_of_norm_bounded (f:=fun n ↦ f (n+H))
    ((hasSum_geometric_of_lt_one hq h1).mul_left (C*q^H)) (fun n ↦ by
      rw [Real.norm_eq_abs]
      calc |f (n+H)| ≤ _ := hf _
           _ = _ := by rw [pow_add]; ring)
  simpa only [Real.norm_eq_abs,error,div_eq_mul_inv] using he

theorem nonzero_iff {f : ℕ → ℝ} {C q : ℝ} (hq : 0≤q) (h1 : q<1)
    (hf : ∀ n, |f n|≤C*q^n) :
    (∑' n, f n) ≠ 0 ↔ ∃ H : ℕ, error C q H < |∑ n ∈ Finset.range H, f n| := by
  constructor
  · intro hv
    have ht : Tendsto (error C q) atTop (𝓝 0) := by
      change Tendsto (fun n : ℕ ↦ C*q^n/(1-q)) atTop (𝓝 0)
      simpa using (tendsto_const_nhds (x:=C) |>.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq h1)).div_const (1-q)
    obtain ⟨H,hH⟩ := (ht.eventually_lt_const (half_pos (abs_pos.mpr hv))).exists
    refine ⟨H,?_⟩
    have h := enclosure hq h1 hf H
    have ha := abs_add_le ((∑' n, f n) - ∑ n ∈ Finset.range H, f n) (∑ n ∈ Finset.range H, f n)
    rw [sub_add_cancel] at ha
    linarith
  · rintro ⟨H,hH⟩ hzero
    have h := enclosure hq h1 hf H
    rw [hzero, zero_sub, abs_neg] at h
    linarith

end
end BSDGeometricEnclosure

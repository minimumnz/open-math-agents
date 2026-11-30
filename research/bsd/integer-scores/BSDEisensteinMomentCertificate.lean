import BSDEisensteinCentralModel
import BSDLogMomentEnclosure

/-! Finite Fourier sums detecting each nonzero central moment for arbitrary periodic Eisenstein weights. -/
namespace BSDEisensteinMomentCertificate
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellPrior BSDEisensteinRectangular
open BSDEisensteinPoisson BSDEisensteinDualBounds BSDEisensteinCentralModel
open BSDPairedThetaSeries BSDPairedMoments BSDLogMomentEnclosure
noncomputable section
variable {E : Affine ℚ} (V : Model E)

def coeff (r n : ℕ) : ℝ := (OMAJ0.leadE_latticeCoeff V.a V.b n:ℝ) + (-1:ℝ)^r*V.other n
def bound := (8 + multiplier (2*V.M)*6)*mass (2*V.M) (rectangular V.a V.b)

theorem coeff_bound (r n : ℕ) : |coeff V r n|≤bound V*n := by
  have ha := primal_bound V.hM V.ha V.hb n
  have hb := dual_bound V.M V.a V.b n
  unfold coeff Model.other
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  unfold bound
  linarith

private theorem summable {c : ℕ → ℝ} (hc : LinearBound c) (r : ℕ) :
    Summable (term r c V.κ) := by
  obtain ⟨K,h⟩ := hc
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr V.κ_pos))).mul_left (constant r K V.κ))
    (fun n ↦ by simpa only [Real.norm_eq_abs] using geometric h V.κ_pos r n)

theorem moment_eq (r : ℕ) : V.moment r = ((∑' n, term r (coeff V r) V.κ n : ℝ):ℂ) := by
  have hsum := (summable V V.primary_bound r).tsum_add ((summable V V.other_bound r).mul_left ((-1:ℝ)^r))
  have he : ∀ n, term r (coeff V r) V.κ n =
      term r (Model.primary E) V.κ n + (-1:ℝ)^r*term r V.other V.κ n := by
    intro n; unfold term coeff Model.primary; rw [V.coeff]; ring
  rw [tsum_congr he,hsum,tsum_mul_left]
  simp only [Model.moment,expansion V.primary_bound V.κ_pos,expansion V.other_bound V.κ_pos,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one]

def finiteSum (r H : ℕ) := ∑ n ∈ Finset.range H, term r (coeff V r) V.κ n
def radius (r H : ℕ) := BSDGeometricEnclosure.error (constant r (bound V) V.κ) (Real.exp (-V.κ)) H
def Detected (r H : ℕ) : Prop := radius V r H < |finiteSum V r H|

theorem enclosure (r H : ℕ) : ‖V.moment r - (finiteSum V r H:ℂ)‖ ≤ radius V r H := by
  rw [moment_eq,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact BSDGeometricEnclosure.enclosure (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr V.κ_pos)) (geometric (coeff_bound V r) V.κ_pos r) H

theorem detected_iff (r : ℕ) : V.moment r≠0 ↔ ∃ H : ℕ, Detected V r H := by
  rw [moment_eq, ne_eq,Complex.ofReal_eq_zero]
  exact BSDGeometricEnclosure.nonzero_iff (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr V.κ_pos)) (geometric (coeff_bound V r) V.κ_pos r)

theorem order_iff {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L) (r : ℕ) :
    meromorphicOrderAt L 1 = r ↔ (∀ n<r, ∀ H, ¬Detected V n H) ∧ ∃ H, Detected V r H := by
  rw [V.order_iff hL,detected_iff]
  have hz (n : ℕ) : V.moment n=0 ↔ ∀ H, ¬Detected V n H := by
    simpa only [not_not,not_exists] using not_congr (detected_iff V n)
  simp only [hz]

theorem weakBSD_iff : NumberField.WeakBSD E ↔
    (∀ n<Module.finrank ℤ E.Point, ∀ H, ¬Detected V n H) ∧
      ∃ H, Detected V (Module.finrank ℤ E.Point) H := by
  constructor
  · rintro ⟨L,hL,ho⟩
    exact (order_iff V hL _).mp ho
  · intro h
    exact ⟨V.canonical,V.continuation,(order_iff V V.continuation _).mpr h⟩

end
end BSDEisensteinMomentCertificate

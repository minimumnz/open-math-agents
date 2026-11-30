import BSDLogMomentQuadrature
import BSDMordellCentralByCubes

/-! A central moment is nonzero exactly when elementary finite sampling separates it from zero. -/
namespace BSDMordellFiniteMoments
open WeierstrassCurve WeierstrassCurve.Affine BSDEisensteinCentralModel
open BSDEisensteinMomentCertificate BSDLogMomentEnclosure BSDLogMomentQuadrature
open Filter Topology
noncomputable section
variable {E : Affine ℚ} (V : Model E)

/-- Sum over the first H Fourier terms using a finite grid on the positive real axis. -/
def sample (r H j : ℕ) : ℝ := ∑ n ∈ Finset.range H, coeff V r n *
  lower r (V.κ*n) (mesh j) (steps j)

def gridError (r H j : ℕ) : ℝ := ∑ n ∈ Finset.range H, |coeff V r n| *
  err r (V.κ*n) (mesh j) (steps j)

def Separates (r H j : ℕ) : Prop := radius V r H + gridError V r H j < |sample V r H j|

private theorem zero_coeff (r : ℕ) : coeff V r 0 = 0 := abs_nonpos_iff.mp (by simpa using coeff_bound V r 0)

theorem grid_bound (r H j : ℕ) : |finiteSum V r H - sample V r H j| ≤ gridError V r H j := by
  unfold finiteSum sample gridError
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum; intro n _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [term,zero_coeff]
  have hx := mul_pos V.κ_pos (Nat.cast_pos.mpr hn)
  obtain ⟨hl,hu⟩ := BSDLogMomentQuadrature.enclosure r hx (mesh_nonneg j) (steps j)
  unfold term
  rw [←mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

theorem grid_converges (r H : ℕ) : Tendsto (gridError V r H) atTop (𝓝 0) := by
  unfold gridError
  rw [show (0:ℝ) = ∑ _n ∈ Finset.range H, (0:ℝ) by simp]
  apply tendsto_finsetSum
  intro n _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_coeff]
  simpa only [mul_zero] using (converges r (mul_pos V.κ_pos (Nat.cast_pos.mpr hn))).const_mul |coeff V r n|

theorem moment_ne_zero_iff (r : ℕ) : V.moment r ≠ 0 ↔ ∃ H j : ℕ, Separates V r H j := by
  rw [detected_iff]
  constructor
  · rintro ⟨H,hH⟩
    change radius V r H < |finiteSum V r H| at hH
    obtain ⟨j,hj⟩ := ((grid_converges V r H).eventually_lt_const (half_pos (sub_pos.mpr hH))).exists
    have he := grid_bound V r H j
    have h := abs_add_le (finiteSum V r H - sample V r H j) (sample V r H j)
    rw [sub_add_cancel] at h
    exact ⟨H,j,by unfold Separates; linarith⟩
  · rintro ⟨H,j,hj⟩
    have he := grid_bound V r H j
    have h := abs_add_le (sample V r H j-finiteSum V r H) (finiteSum V r H)
    rw [sub_add_cancel,abs_sub_comm (sample V r H j)] at h
    exact ⟨H,by unfold Separates at hj; unfold Detected; linarith⟩

theorem order_iff {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L) (r : ℕ) :
    meromorphicOrderAt L 1 = r ↔
      (∀ n<r, ∀ H j, ¬Separates V n H j) ∧ ∃ H j, Separates V r H j := by
  rw [V.order_iff hL,moment_ne_zero_iff]
  have hz (n : ℕ) : V.moment n=0 ↔ ∀ H j, ¬Separates V n H j := by
    simpa only [not_not,not_exists] using not_congr (moment_ne_zero_iff V n)
  simp only [hz]

/-- Some finite test succeeds on every rational curve with j = 0. -/
theorem exists_separating [E.IsElliptic] (hj : E.j=0) :
    ∃ r H j : ℕ, Separates V r H j := by
  obtain ⟨L,r,_,hL,ho⟩ := BSDMordellPrior.OMAJ0.hasseWeil_of_j_eq_zero E hj
  exact ⟨r,((order_iff V hL r).mp ho).2⟩

/-- A successful finite inequality unconditionally bounds the central order from above. -/
theorem upper_of_separates [E.IsElliptic] (hj : E.j=0) {r H j : ℕ} (hs : Separates V r H j)
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L) :
    ∃ k ≤ r, meromorphicOrderAt L 1 = k := by
  obtain ⟨F,k,_,hF,ho⟩ := BSDMordellPrior.OMAJ0.hasseWeil_of_j_eq_zero E hj
  have h := ((order_iff V hF k).mp ho).1
  exact ⟨k,le_of_not_gt (fun e ↦ h r e H j hs),(meromorphicOrderAt_congr (hL.unique hF 1)).trans ho⟩

open BSDMordellScaling BSDMordellRankByCubes BSDMordellCentralByCubes in
theorem j_zero_iff :
    (∀ (E : Affine ℚ) [E.IsElliptic], E.j=0 → NumberField.WeakBSD E) ↔
    ∀ (b : ℤ) (hb : 0<b) (hf : ∀ p : ℕ, p.Prime → ¬(p:ℤ)^6 ∣ b), ∃ r : ℕ,
      count b (by exact_mod_cast hb.ne') *
          count (-27*(b:ℚ)) (mul_ne_zero (by norm_num) (by exact_mod_cast hb.ne')) =
        3^r*torsionFactor b ∧
      (∀ n<r, ∀ H j, ¬Separates (model b hb hf) n H j) ∧ ∃ H j, Separates (model b hb hf) r H j := by
  rw [BSDMordellCentralByCubes.j_zero_iff]
  have hn {F : Affine ℚ} (V : Model F) (n : ℕ) :
      (∃ H, Detected V n H) ↔ ∃ H j, Separates V n H j := (detected_iff V n).symm.trans (moment_ne_zero_iff V n)
  have hz {F : Affine ℚ} (V : Model F) (n : ℕ) :
      (∀ H, ¬Detected V n H) ↔ ∀ H j, ¬Separates V n H j := by simpa only [not_exists] using not_congr (hn V n)
  simp only [hz,hn]

end
end BSDMordellFiniteMoments

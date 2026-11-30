import BSDMellinVariation
import BSDRankTwoModels

/-! Both signs actually occur above t = 1 for each of the two rank-two theta kernels. -/
namespace BSDCongruentVariation
noncomputable section
open BSDMellinVariation BSDPrimeAbel BSDSecondMellin BSDRankTwoModels OMABL Set MeasureTheory

def evenKernel {N : ℕ} (hsq : Squarefree N) (ho : Odd N) (hr : N%8=1 ∨ N%8=3) : Kernel 0 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast ho.pos
  have hk : 0 < scale N := by unfold scale; positivity
  have hb := leadB_tw_bound N
  have hinv (t : ℝ) (ht : 0 < t) : theta N (1/t) = t^2 * theta N t :=
    OMACM8.cm8HE_theta_fe (even_theta hsq ho hr) ht
  exact {
    theta := theta N
    continuousOn := OMACM8.cm8HE_continuousOn_theta hk hb
    rapid := OMACM8.cm8HE_theta_isBigO hk hb
    inversion := fun t ht ↦ by simpa only [pow_zero,one_mul] using hinv t ht }

def rankTwoKernel {N : ℕ} (hN : N=41 ∨ N=65) : Kernel 0 :=
  evenKernel (N:=N) (by rcases hN with rfl | rfl <;> decide +kernel) (by rcases hN with rfl | rfl <;> decide)
    (by rcases hN with rfl | rfl <;> decide)

theorem completed_zero {N : ℕ} (hN : N=41 ∨ N=65) : (rankTwoKernel hN).completed 1 = 0 := by
  have hn : 0 < (N:ℝ) := by rcases hN with rfl | rfl <;> norm_num
  have hk : 0 < scale N := by unfold scale; positivity
  have hc := (BSDCentralVanishing.central_vanishing hN).1
  simpa [rankTwoKernel,Kernel.completed,evenKernel,canonical,hk.ne',Complex.ofReal_ne_zero.mpr hk.ne'] using hc

theorem logWeighted_at_one {N : ℕ} (hN : N=41 ∨ N=65) :
    0 < ((rankTwoKernel hN).logWeighted.completed 1).re := by
  let K := rankTwoKernel hN
  have h := K.logWeighted_derivative 0 1
  have hz : K.completed 1 = 0 := completed_zero hN
  simp only [iteratedDeriv_zero,zero_add,hz] at h
  rw [show (rankTwoKernel hN).logWeighted.completed 1 = iteratedDeriv 2 K.completed 1 from h]
  have h2 := K.central_derivative 1
  change iteratedDeriv 2 K.completed 1 = ((2 * moment N : ℝ):ℂ) at h2
  rw [h2,Complex.ofReal_re]
  exact mul_pos two_pos (moment_positive hN)

theorem both_signs {N : ℕ} (hN : N=41 ∨ N=65) :
    (∃ u > 1, theta N u < 0) ∧ (∃ v > 1, 0 < theta N v) := by
  let K := rankTwoKernel hN
  have hc' : K.completed 1 = 0 := completed_zero hN
  have hgt : (0:ℕ∞) < analyticOrderAt K.completed 1 := by
    have H : (↑(1:ℕ):ℕ∞) ≤ analyticOrderAt K.completed 1 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (K.entire.analyticAt 1)).mpr
        (by
          intro i hi
          obtain rfl : i=0 := by omega
          simpa using hc')
    exact lt_of_lt_of_le (by simp) H
  have hw : ∃ t > 1, theta N t ≠ 0 := by
    by_contra! hz
    have hm : moment N = 0 := by
      unfold moment
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      rw [hz t ht,zero_mul]
    exact (moment_positive hN).ne' hm
  have hc1 (t : ℝ) : K.chart 1 t = theta N t := by
    simp [K,Kernel.chart,Kernel.weight,rankTwoKernel,evenKernel]
  have H := K.both_signs_of_order_gt 1 (by simpa using hgt) (by simpa only [hc1] using hw)
  simpa only [hc1] using H

end
end BSDCongruentVariation

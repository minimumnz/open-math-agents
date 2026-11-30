import BSDFermatFirstMomentBound

/-! Finite analytic order-one certificates for the twists by 17 and −11. -/
namespace BSDFermatOddMoments
open BSDFermatTwistTheta BSDFermatTwistParity BSDFermatTwistCoefficients
open BSDFermatFirstMomentBound BSDFermatTwoMoments BSDSecondCertificate BSDMordellPrior
noncomputable section

theorem order_one_of_bound {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs) (ha : Away D.natAbs)
    (h3 : D.natAbs%3=2) (M : ℕ) (hM : 0<M) (l u : ℚ) (hl : 0<l)
    (hk : (l:ℝ)≤ scale D.natAbs) (hk' : scale D.natAbs≤(u:ℝ)) (hu : u≤1)
    (cert : majorant (c D.natAbs) (1/(1+l)) M<l*dyadic (1-u)) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ HasseWeil.HasMeromorphicContinuation (E D) L ∧ meromorphicOrderAt L 1=1 := by
  apply OMAF36.leadF2_order_one_of_fe (E D) (c D.natAbs) (coeff hD hs ha) (bound _) (scale D.natAbs) (scale_pos hs)
  · intro t ht
    simpa [BSDFermatTwistTransform.sign,h3] using inversion hs ha ht
  · exact summable hD hs ha
  · exact positive _ _ hM l u hl hk hk' hu cert

set_option maxRecDepth 32768 in
private theorem cert11 : majorant (fast 11) (1/(1+109/1000)) 96 < 109/1000*dyadic (1-111/1000) := by decide +kernel

set_option maxRecDepth 32768 in
private theorem cert17 : majorant (fast 17) (1/(1+709/10000)) 128 < 709/10000*dyadic (1-715/10000) := by decide +kernel

theorem simple_neg11 : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ HasseWeil.HasMeromorphicContinuation (E (-11)) L ∧ meromorphicOrderAt L 1=1 := by
  have p : Nat.Prime (-11:ℤ).natAbs := by decide
  obtain ⟨hl,hu⟩ := scale_interval 11 (109/1000) (111/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply order_one_of_bound (D:=-11) (by decide) p.squarefree (OMAF36.leadF2_prime_factors p (by decide))
    (by decide) 96 (by decide) (109/1000) (111/1000) (by norm_num) (by simpa using hl) (by simpa using hu) (by norm_num)
  rw [majorant_eq _ _ (by decide)]; simpa using cert11

theorem simple17 : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ HasseWeil.HasMeromorphicContinuation (E 17) L ∧ meromorphicOrderAt L 1=1 := by
  have p : Nat.Prime 17 := by decide
  obtain ⟨hl,hu⟩ := scale_interval 17 (709/10000) (715/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply order_one_of_bound (D:=17) (by decide) p.squarefree (OMAF36.leadF2_prime_factors p (by decide))
    (by decide) 128 (by decide) (709/10000) (715/10000) (by norm_num) hl hu (by norm_num)
  rw [majorant_eq _ _ (by decide)]; exact cert17

end
end BSDFermatOddMoments

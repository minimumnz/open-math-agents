import BSDFermatSecondMomentBound

/-! Finite rational certificates for the second logarithmic moment of two Fermat twists. -/
namespace BSDFermatTwoMoments
open BSDFermatTwistTheta BSDFermatTwistParity BSDSecondCertificate BSDMordellPrior.OMAJ0
open MeasureTheory Set
noncomputable section

private def box := (Finset.Icc (-24:ℤ) 24) ×ˢ (Finset.Icc (-24:ℤ) 24)
private def fast (d n : ℕ) : ℤ := jacobiSym n d * ∑ w ∈ box.filter (fun z ↦ z.1%3=1 ∧ z.2%3=0),
  if w.1^2-w.1*w.2+w.2^2=(n:ℤ) then w.1 else 0

private theorem small_coeff (d : ℕ) {n : ℕ} (hn : n<384) : c d n=fast d n := by
  have hs : ∀ a b : ℤ, a^2-a*b+b^2=n → -24≤a ∧ a≤24 := by
    intro a b hab
    have hh : (n:ℤ)<384 := by exact_mod_cast hn
    have h : 3*a^2≤4*(n:ℤ) := by nlinarith [sq_nonneg (a-2*b)]
    constructor
    · by_contra! H; have := mul_self_le_mul_self (by decide : (0:ℤ)≤24) (show 24≤ -a by omega); nlinarith
    · by_contra! H; have := mul_self_le_mul_self (by decide : (0:ℤ)≤24) (show 24≤a by omega); nlinarith
  have e : leadE_fiber n=box.filter (fun w ↦ w.1^2-w.1*w.2+w.2^2=(n:ℤ)) := by
    ext ⟨a,b⟩
    rw [leadE_mem_fiber,Finset.mem_filter]
    refine ⟨fun H ↦ ⟨?_,H⟩,And.right⟩
    simpa [box] using And.intro (hs a b H) (hs b a (by linarith))
  unfold BSDFermatTwistTheta.c fast
  rw [BSDFermatCubicCoefficients.coeff,e,Finset.sum_filter,Finset.sum_filter]
  congr 1; apply Finset.sum_congr rfl; intro w _
  split_ifs <;> tauto

private theorem majorant_eq (d M : ℕ) (hM : M≤384) (q : ℚ) :
    majorant (c d) q M=majorant (fast d) q M := by
  unfold majorant
  apply congrArg (·+_); apply Finset.sum_congr rfl
  intro n hn; rw [small_coeff d ((Finset.mem_range.mp hn).trans_le hM)]

private theorem scale_interval (d : ℕ) (l u : ℚ) (hd : 0<d) (hl : 0≤l) (hu : 0≤u)
    (h₁ : l*(26/5)*d≤2*(3.14:ℚ)) (h₂ : 2*(3.15:ℚ)≤u*(519/100)*d) :
    (l:ℝ) ≤ scale d ∧ scale d≤(u:ℝ) := by
  have hrad : Real.sqrt 27≤26/5 := (Real.sqrt_le_iff).mpr (by constructor <;> norm_num)
  have hrad' : 519/100≤Real.sqrt 27 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h₁' := (Rat.cast_le (K:=ℝ)).mpr h₁
  have h₂' := (Rat.cast_le (K:=ℝ)).mpr h₂
  push_cast at h₁' h₂'
  have lpos : 0≤(l:ℝ) := by exact_mod_cast hl
  have upos : 0≤(u:ℝ) := by exact_mod_cast hu
  unfold scale
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    calc (l:ℝ)*_ ≤ l*(26/5)*d := by rw [mul_assoc]; gcongr
         _ ≤ _ := by linarith [Real.pi_gt_d2]
  · apply (div_le_iff₀ (by positivity)).mpr
    calc 2*Real.pi ≤ (u:ℝ)*(519/100)*d := by linarith [Real.pi_lt_d2]
         _ ≤ _ := by rw [mul_assoc]; gcongr

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
private theorem check_85 : majorant (fast 85) (1/(1+1/72)) 256 <
    1/72*(3/2)*(9*(1-1/69)^21+7*(1-1/69)^55+9*(1-1/69)^149) := by decide +kernel

theorem positive_85 : 0 < ∫ t in Ioi (1:ℝ),
    (∑' n : ℕ, (c 85 n:ℝ)*Real.exp (-scale 85*n*t))*(Real.log t)^2 := by
  obtain ⟨hl,hu⟩ := scale_interval 85 (1/72) (1/69) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply BSDFermatSecondMomentBound.positive_of_check 85 256 (by norm_num) _ _ (by norm_num) hl hu (by norm_num)
  rw [majorant_eq _ _ (by norm_num)]
  exact check_85

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
private theorem check_109 : majorant (fast 109) (1/(1+1/92)) 384 <
    1/92*(3/2)*(9*(1-1/89)^21+7*(1-1/89)^55+9*(1-1/89)^149) := by decide +kernel

theorem positive_109 : 0 < ∫ t in Ioi (1:ℝ),
    (∑' n : ℕ, (c 109 n:ℝ)*Real.exp (-scale 109*n*t))*(Real.log t)^2 := by
  obtain ⟨hl,hu⟩ := scale_interval 109 (1/92) (1/89) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply BSDFermatSecondMomentBound.positive_of_check 109 384 (by norm_num) _ _ (by norm_num) hl hu (by norm_num)
  rw [majorant_eq _ _ (by norm_num)]
  exact check_109

end
end BSDFermatTwoMoments

import BSDFermatTwistParity
import BSDWeightedMellinBounds

/-! A positive second logarithmic moment for the Fermat twist by −31. -/
namespace BSDFermatMinus31Moment
open BSDFermatTwistTheta BSDFermatTwistParity BSDSecondCertificate BSDMordellPrior.OMAJ0
open MeasureTheory Set
noncomputable section

private def box := (Finset.Icc (-16:ℤ) 16) ×ˢ (Finset.Icc (-16:ℤ) 16)
private def fast (n : ℕ) : ℤ := jacobiSym n 31 * ∑ w ∈ box.filter (fun z ↦ z.1%3=1 ∧ z.2%3=0),
  if w.1^2-w.1*w.2+w.2^2=(n:ℤ) then w.1 else 0

private theorem small_coeff {n : ℕ} (hn : n<128) : c 31 n=fast n := by
  have hs : ∀ a b : ℤ, a^2-a*b+b^2=n → -16≤a ∧ a≤16 := by
    intro a b hab
    have hh : (n:ℤ)<128 := by exact_mod_cast hn
    have h : 3*a^2≤4*(n:ℤ) := by nlinarith [sq_nonneg (a-2*b)]
    constructor
    · by_contra! H; have := mul_self_le_mul_self (by decide : (0:ℤ)≤16) (show 16≤ -a by omega); nlinarith
    · by_contra! H; have := mul_self_le_mul_self (by decide : (0:ℤ)≤16) (show 16≤a by omega); nlinarith
  have e : leadE_fiber n=box.filter (fun w ↦ w.1^2-w.1*w.2+w.2^2=(n:ℤ)) := by
    ext ⟨a,b⟩
    rw [leadE_mem_fiber,Finset.mem_filter]
    refine ⟨fun H ↦ ⟨?_,H⟩,And.right⟩
    simpa [box] using And.intro (hs a b H) (hs b a (by linarith))
  unfold BSDFermatTwistTheta.c fast
  rw [BSDFermatCubicCoefficients.coeff,e,Finset.sum_filter,Finset.sum_filter]
  congr 1; apply Finset.sum_congr rfl; intro w _
  split_ifs <;> tauto

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem computation : majorant fast (27/28) 128 <
    1/27*(9*(24/25)^21+7*(24/25)^55+9*(24/25)^149) := by decide +kernel

private theorem scale_bounds : 1/27 ≤ scale 31 ∧ scale 31 ≤ 1/25 := by
  have hs : Real.sqrt 27 ≤ 26/5 := (Real.sqrt_le_iff).mpr (by constructor <;> norm_num)
  have hlow : (51:ℝ)/10 ≤ Real.sqrt 27 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold scale
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr; norm_num; linarith [Real.pi_gt_three]
  · apply (div_le_iff₀ (by positivity)).mpr; norm_num; linarith [Real.pi_lt_d2]

private def W : BSDWeightedMellinBounds.Weight := {
  val := fun t ↦ (Real.log t)^2
  measurable := by fun_prop
  nonneg := fun _ ↦ sq_nonneg _
  bound := fun _ ht ↦ BSDSecondIntegral.log_sq_le ht }

theorem positive : 0 < ∫ t in Ioi (1:ℝ),
    (∑' n : ℕ, (c 31 n:ℝ)*Real.exp (-scale 31*n*t))*(Real.log t)^2 := by
  let k := scale 31
  let q := Real.exp (-k)
  have hk : 0<k := lt_of_lt_of_le (by norm_num) scale_bounds.1
  have hq0 : 0≤q := (Real.exp_pos _).le
  have hl : (24/25:ℝ) ≤ q := by
    have ha := Real.add_one_le_exp (-k); have hu : k≤1/25 := scale_bounds.2; dsimp [q]; linarith
  have hu : q≤(27/28:ℚ) := by
    dsimp [q]; rw [Real.exp_neg,←one_div,div_le_iff₀ (Real.exp_pos _)]
    have h := Real.add_one_le_exp k; have hh : 1/27≤k := scale_bounds.1; norm_num; linarith
  have hb (n : ℕ) : |(c 31 n:ℝ)|≤3*n := by exact_mod_cast bound 31 n
  apply BSDWeightedMellinBounds.positive W hk (fun m ↦ (c 31 m:ℝ)) hb (by simp [first])
    (h:=BSDSteppedMellin.weight q) (BSDSteppedMellin.kernel_lower hk)
  have lossBound := sum_loss_le (c 31) hb (27/28) (by norm_num) (by norm_num) hq0 hu 128 (by decide)
  have same : majorant (c 31) (27/28) 128=majorant fast (27/28) 128 := by
    unfold majorant
    apply congrArg (·+_); apply Finset.sum_congr rfl; intro m hm; rw [small_coeff (Finset.mem_range.mp hm)]
  rw [same] at lossBound
  apply lt_of_le_of_lt lossBound
  have hcert := (Rat.cast_lt (K:=ℝ)).mpr computation
  push_cast at hcert
  apply lt_of_lt_of_le hcert
  unfold BSDSteppedMellin.weight
  gcongr <;> first | exact scale_bounds.1 | exact hl | norm_num

end
end BSDFermatMinus31Moment

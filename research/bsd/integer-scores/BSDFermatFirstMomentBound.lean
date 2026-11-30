import BSDFermatTwoMoments

/-! A finite lower bound for the first logarithmic moment. -/
namespace BSDFermatFirstMomentBound
open BSDWeightedMellinBounds BSDSecondCertificate BSDFermatTwistTheta BSDFermatTwistParity
open MeasureTheory Set
noncomputable section

private def W : Weight where
  val := fun t ↦ max 0 (Real.log t)
  measurable := by fun_prop
  nonneg := fun _ ↦ le_max_left _ _
  bound := fun t h ↦ max_le (by linarith) (Real.log_le_sub_one_of_pos (by linarith))

def dyadic {S : Type*} [Field S] (q : S) := (2/3:S)*(q^2+q^4+q^8+q^16)

private theorem low {k : ℝ} (hk : 0<k) : dyadic (Real.exp (-k))/k≤J W k := by
  let s : Finset (ℕ × ℝ) := {(2,2/3),(4,2/3),(8,2/3),(16,2/3)}
  have h := steps W hk s (by simp [s]) (by
    intro t ht
    have L (j : ℕ) (hh : (2:ℝ)^j<t) : (j:ℝ)*(2/3)≤Real.log t := by
      have h' := Real.log_le_log (by positivity) hh.le
      rw [Real.log_pow] at h'
      exact (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] : (2/3:ℝ)≤Real.log 2) (Nat.cast_nonneg _)).trans h'
    have h1 := L 1; have h2 := L 2; have h3 := L 3; have h4 := L 4
    norm_num at h1 h2 h3 h4
    norm_num [s,W,Finset.sum_insert]
    have lm := le_max_right (0:ℝ) (Real.log t)
    have lp := le_max_left (0:ℝ) (Real.log t)
    split_ifs <;> try norm_num <;> first | linarith [h4 (by linarith)] | linarith [h3 (by linarith)] | linarith [h2 (by linarith)] | linarith [h1 (by linarith)])
  simpa [s,dyadic,Finset.sum_insert,mul_add,add_assoc] using h

private theorem J_eq (k : ℝ) : J W k=BSDMordellPrior.OMARN.leadN_I k := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change _*max 0 (Real.log t)=_*Real.log t
  rw [max_eq_right (Real.log_nonneg (Set.mem_Ioi.mp ht).le)]

theorem positive (d M : ℕ) (hM : 0<M) (l u : ℚ) (hl : 0<l)
    (hlk : (l:ℝ)≤ scale d) (hku : scale d≤(u:ℝ)) (hu : u≤1)
    (cert : majorant (c d) (1/(1+l)) M<l*dyadic (1-u)) :
    0<∑' n : ℕ, (c d n:ℝ)*BSDMordellPrior.OMARN.leadN_I (scale d*n) := by
  let k := scale d
  let q := Real.exp (-k)
  have hlr : (0:ℝ)<l := by exact_mod_cast hl
  have hk : 0<k := hlr.trans_le hlk
  have hq : 0≤q := (Real.exp_pos _).le
  have hub : q≤((1/(1+l):ℚ):ℝ) := by
    push_cast; dsimp [q]; rw [Real.exp_neg,←one_div]; apply one_div_le_one_div_of_le (by positivity); linarith [Real.add_one_le_exp k]
  have hn : (0:ℝ)≤1-u := by exact_mod_cast sub_nonneg.mpr hu
  have hlb : (1:ℝ)-u≤q := by dsimp [q]; linarith [Real.add_one_le_exp (-k)]
  have hb (n : ℕ) : |(c d n:ℝ)|≤3*n := by exact_mod_cast bound d n
  have huq : (1:ℚ)/(1+l)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have loss := sum_loss_le (c d) hb _ (by positivity) huq hq hub M hM
  have hc := (Rat.cast_lt (K:=ℝ)).mpr cert
  simp only [dyadic,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_pow,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat] at hc
  have hh : (∑' n, BSDSecondCertificate.loss (fun m ↦ (c d m:ℝ)) q n)<k*dyadic q := by
    apply lt_of_le_of_lt loss
    apply lt_of_lt_of_le hc
    unfold dyadic; gcongr
  have H := BSDWeightedMellinBounds.positive W hk _ hb (by simp [first]) (low hk) hh
  rw [(series W hk hb).2] at H
  simpa only [J_eq] using H

end
end BSDFermatFirstMomentBound

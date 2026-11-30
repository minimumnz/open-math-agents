import BSDFermatFirstMomentBound

/-! Finite first-derivative certificates from a tangent line to the logarithm
at eight, with signed Fourier coefficients and a geometric tail. -/
namespace BSDFermatLogTangent
open BSDWeightedMellinBounds BSDSecondCertificate BSDFermatFirstMomentBound
open BSDFermatTwistTheta BSDFermatTwistParity MeasureTheory Set BSDMordellPrior
noncomputable section

theorem log_tangent {t : ℝ} (ht : 1≤t) : Real.log t≤49/40+(t-1)/8 := by
  have H := Real.log_le_sub_one_of_pos (by positivity : 0<t/8)
  rw [Real.log_div (by linarith) (by norm_num),show (8:ℝ)=2^3 by norm_num,Real.log_pow] at H
  linarith [Real.log_two_lt_d9]

theorem upper_log {a : ℝ} (ha : 0<a) :
    J W a ≤ (1/8+49/40*a)*Real.exp (-a)/a^2 := by
  let f := fun t : ℝ ↦ Real.exp (-a*t)*(49/40)
  let g := fun t : ℝ ↦ (Real.exp (-a*t)*(t-1))*(1/8)
  have hf : IntegrableOn f (Ioi 1) := (exp_neg_integrableOn_Ioi 1 ha).mul_const _
  have hg : IntegrableOn g (Ioi 1) := (OMACM2.cm2Ia_integrableOn_major ha).mul_const _
  calc
    _ ≤ ∫ t in Ioi (1:ℝ), f t+g t := by
      apply setIntegral_mono_on (integrable W ha) (hf.add hg) measurableSet_Ioi
      intro t ht
      change Real.exp (-a*t)*max 0 (Real.log t)≤_
      rw [max_eq_right (Real.log_nonneg ht.le)]
      have h := mul_le_mul_of_nonneg_left (log_tangent ht.le) (Real.exp_pos (-a*t)).le
      dsimp [f,g]; linarith
    _ = _ := by
      rw [integral_add hf hg]
      dsimp [f,g]
      rw [integral_mul_const,integral_mul_const,OMACM2.cm2Ia_integral_major ha,
        integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
      simp only [mul_one]; field_simp; ring

def gain {S : Type*} [Field S] [LinearOrder S] [IsStrictOrderedRing S]
    (l u : S) (a : ℤ) (m : ℕ) : S :=
  if 0≤a then a*l/m*dyadic ((1-u)^m)
  else (-a:S)*(1-u)^m/(m:S)^2*max 0 (7/8-49/40*u*m)

def head (c : ℕ → ℤ) (l u : ℚ) (H : ℕ) := ∑ m ∈ Finset.Icc 1 H, gain l u (c m) m

private theorem term {k l u : ℝ} (hl : 0<l) (hlk : l≤k) (hku : k≤u) (hu : u≤1)
    (a : ℕ → ℤ) {m : ℕ} (hm : 0 < m) :
    gain l u (a m) m ≤ k^2*((a m:ℝ)*J W (k*m))+loss (fun n ↦ (a n:ℝ)) (Real.exp (-k)) m := by
  have hk := hl.trans_le hlk
  have hp : 0<(m:ℝ) := by exact_mod_cast hm
  have ha := mul_pos hk hp
  let q := Real.exp (-k)^m
  have eq : Real.exp (-(k*m))=q := by dsimp [q]; rw [←Real.exp_nat_mul]; congr 1; ring
  have hq : (1-u)^m≤q := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-k)]) _
  have q0 : 0≤(1-u)^m := pow_nonneg (by linarith) _
  have qpos : 0≤q := q0.trans hq
  unfold gain loss
  split_ifs with h
  · have hc : (0:ℝ)≤a m := by exact_mod_cast h
    rw [max_eq_left (by linarith : -(a m:ℝ)≤0),zero_mul,zero_div,add_zero]
    have H := (div_le_iff₀ ha).mp (low ha)
    rw [eq] at H
    have lower : dyadic ((1-u)^m)≤dyadic q := by unfold dyadic; gcongr
    have pos : 0≤dyadic ((1-u)^m) := by unfold dyadic; positivity
    have e : l*dyadic ((1-u)^m)≤k*(J W (k*m)*(k*m)) :=
      mul_le_mul hlk (lower.trans H) pos hk.le
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_left e hc]
  · have hc : 0≤ -(a m:ℝ) := by exact_mod_cast (by omega : 0 ≤ -a m)
    rw [max_eq_right hc]
    have hcap := (le_div_iff₀ (sq_pos_of_pos ha)).mp (upper_log ha)
    have hbasic := (le_div_iff₀ (sq_pos_of_pos ha)).mp (upper W ha)
    rw [eq] at hcap hbasic
    have rebate : (1-u)^m*max 0 (7/8-49/40*u*m)≤q-J W (k*m)*(k*m)^2 := by
      by_cases hn : 0≤7/8-49/40*u*(m:ℝ)
      · rw [max_eq_right hn]
        have hv := mul_le_mul hq (by nlinarith only [mul_le_mul_of_nonneg_right hku hp.le] :
          7/8-49/40*u*m≤1-(1/8+49/40*(k*m))) hn qpos
        linarith
      · rw [max_eq_left (le_of_not_ge hn),mul_zero]; linarith
    change -(a m:ℝ)*(1-u)^m/(m:ℝ)^2*max 0 _≤k^2*((a m:ℝ)*J W (k*m))+(-(a m:ℝ))*q/(m:ℝ)^2
    rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hp),add_mul,div_mul_cancel₀ _ (sq_pos_of_pos hp).ne']
    nlinarith only [mul_le_mul_of_nonneg_left rebate hc]

theorem positive (d M H : ℕ) (hM : 0<M) (l u : ℚ) (hl : 0<l)
    (hlk : (l:ℝ)≤ scale d) (hku : scale d≤(u:ℝ)) (hu : u≤1)
    (cert : majorant (c d) (1/(1+l)) M<head (c d) l u H) :
    0<∑' n : ℕ, (c d n:ℝ)*BSDMordellPrior.OMARN.leadN_I (scale d*n) := by
  let k := scale d
  let q := Real.exp (-k)
  have hlr : (0:ℝ)<l := by exact_mod_cast hl
  have hk : 0<k := hlr.trans_le hlk
  have hq : 0≤q := (Real.exp_pos _).le
  have hub : q≤((1/(1+l):ℚ):ℝ) := by
    push_cast; dsimp [q]; rw [Real.exp_neg,←one_div]; apply one_div_le_one_div_of_le (by positivity); linarith [Real.add_one_le_exp k]
  have huq : (1:ℚ)/(1+l)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hb (n : ℕ) : |(c d n:ℝ)|≤3*n := by exact_mod_cast bound d n
  have hneg := sum_loss_le (c d) hb _ (by positivity) huq hq hub M hM
  have hlower := finite_lower W hk (fun n ↦ (c d n:ℝ)) hb (Finset.Icc 1 H)
  have cast_gain (m : ℕ) : ((gain l u (c d m) m : ℚ):ℝ)=gain (l:ℝ) (u:ℝ) (c d m) m := by
    unfold gain; split_ifs <;> simp [dyadic]
  have cast_head : (head (c d) l u H:ℝ)=∑ m ∈ Finset.Icc 1 H, gain (l:ℝ) (u:ℝ) (c d m) m := by
    simp only [head,Rat.cast_sum,cast_gain]
  have hh := Finset.sum_le_sum (fun m (hm : m∈Finset.Icc 1 H) ↦
    term hlr hlk hku (by exact_mod_cast hu) (c d) (Finset.mem_Icc.mp hm).1)
  have hc := (Rat.cast_lt (K:=ℝ)).mpr cert
  rw [cast_head] at hc
  have I := lt_of_le_of_lt hneg (hc.trans_le (hh.trans hlower))
  have hpos := pos_of_mul_pos_right (by linarith only [I] : 0<k^2*(∫ t in Ioi (1:ℝ), (∑' n : ℕ, (c d n:ℝ)*Real.exp (-k*n*t))*W.val t)) (sq_nonneg _)
  rw [(series W hk hb).2] at hpos
  simpa only [J_eq] using hpos

end
end BSDFermatLogTangent

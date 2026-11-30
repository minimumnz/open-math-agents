import BSDLogMomentEnclosure

/-! Finite elementary lower and upper sums for each logarithmic moment kernel. -/
namespace BSDLogMomentQuadrature
open BSDMordellPrior BSDLogMomentEnclosure MeasureTheory Set Real Filter Topology
noncomputable section

def node (h : ℝ) (j : ℕ) := 1 + j*h
def width (x a b : ℝ) := (Real.exp (-x*a)-Real.exp (-x*b))/x
def lower (r : ℕ) (x h : ℝ) (L : ℕ) :=
  ∑ j ∈ Finset.range L, (Real.log (node h j))^r*width x (node h j) (node h (j+1))
def tail (r : ℕ) (x T : ℝ) := r.factorial*Real.exp (-x*T)*(T/x+1/x^2)
def err (r : ℕ) (x h : ℝ) (L : ℕ) := h*(Real.log (node h L))^r + tail r x (node h L)

private theorem width_eq {x : ℝ} (hx : 0<x) (a b : ℝ) :
    width x a b = ∫ t in a..b, Real.exp (-x*t) := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.exp (-x*u)/(-x)) (Real.exp (-x*t)) t := by
    have hd := ((hasDerivAt_const_mul (-x) (x:=t)).exp).div_const (-x)
    simpa only [mul_div_cancel_right₀ _ (neg_ne_zero.mpr hx.ne')] using hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (-x*t))).intervalIntegrable ..)]
  unfold width; ring

private theorem segment {r : ℕ} {x a b : ℝ} (hx : 0<x) (ha : 1≤a) (hab : a≤b) :
    let I := ∫ t in a..b, Real.exp (-x*t)*(Real.log t)^r
    let A := (Real.log a)^r*width x a b
    A ≤ I ∧ I-A ≤ (b-a)*((Real.log b)^r-(Real.log a)^r) := by
  dsimp only
  have lc : ContinuousOn (fun t : ℝ ↦ Real.exp (-x*t)*(Real.log t)^r) (uIcc a b) := by
    apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.pow
    apply Real.continuousOn_log.mono
    rw [uIcc_of_le hab]
    intro y hy
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (ha.trans hy.1))
  have iF := lc.intervalIntegrable (μ:=volume)
  have ex : Continuous (fun t : ℝ ↦ Real.exp (-x*t)) := by fun_prop
  have iA := (ex.intervalIntegrable a b (μ:=volume)).const_mul ((Real.log a)^r)
  rw [width_eq hx,←intervalIntegral.integral_const_mul]
  have hp {t : ℝ} (ht : t ∈ Icc a b) :
      (Real.log a)^r ≤ (Real.log t)^r ∧ (Real.log t)^r ≤ (Real.log b)^r := by
    have hp0 : 0<a := zero_lt_one.trans_le ha
    have hl := Real.log_le_log hp0 ht.1
    have hu := Real.log_le_log (hp0.trans_le ht.1) ht.2
    exact ⟨pow_le_pow_left₀ (Real.log_nonneg ha) hl _,pow_le_pow_left₀ (Real.log_nonneg (ha.trans ht.1)) hu _⟩
  constructor
  · apply intervalIntegral.integral_mono_on hab iA iF
    intro t ht
    simpa [mul_comm] using mul_le_mul_of_nonneg_right (hp ht).1 (Real.exp_pos (-x*t)).le
  · rw [← intervalIntegral.integral_sub iF iA]
    have e : (b-a)*((Real.log b)^r-(Real.log a)^r) =
        ∫ _ in a..b, ((Real.log b)^r-(Real.log a)^r) := by simp; ring
    rw [e]
    apply intervalIntegral.integral_mono_on hab (iF.sub iA) intervalIntegrable_const
    intro t ht
    have hex : Real.exp (-x*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    calc Real.exp (-x*t)*(Real.log t)^r-(Real.log a)^r*Real.exp (-x*t) =
        Real.exp (-x*t)*((Real.log t)^r-(Real.log a)^r) := by ring
         _ ≤ (Real.log t)^r-(Real.log a)^r :=
           mul_le_of_le_one_left (sub_nonneg.mpr (hp ht).1) hex
         _ ≤ _ := sub_le_sub_right (hp ht).2 _

private theorem tail_upper (r : ℕ) {x T : ℝ} (hx : 0<x) (hT : 1≤T) :
    (∫ t in Ioi T, Real.exp (-x*t)*(Real.log t)^r) ≤ tail r x T := by
  have h1 := (integrable r hx).mono_set (Ioi_subset_Ioi hT)
  have h2 := (OMACM2.cm2Ia_integrableOn_major hx).mono_set (Ioi_subset_Ioi hT)
  have h3 := exp_neg_integrableOn_Ioi T hx
  calc _ ≤ ∫ t in Ioi T, (r.factorial:ℝ)*(Real.exp (-x*t)*(t-1)+Real.exp (-x*t)) := by
            apply setIntegral_mono_on h1 ((h2.add h3).const_mul _) measurableSet_Ioi
            intro t ht
            exact (le_abs_self _).trans (term_le_major r x (lt_of_le_of_lt hT ht))
       _ = _ := by
        have h := integral_Ioi_of_hasDerivAt_of_nonneg' (fun t (_ : t ∈ Ici T) ↦ OMACM2.cm2Ia_hasDerivAt hx t)
          (fun t (ht : t ∈ Ioi T) ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hT.trans ht.le)))
          (OMACM2.cm2Ia_tendsto hx)
        rw [integral_const_mul,integral_add h2 h3,h,integral_exp_mul_Ioi (neg_lt_zero.mpr hx)]
        unfold tail; ring

theorem enclosure (r : ℕ) {x h : ℝ} (hx : 0<x) (hh : 0≤h) (L : ℕ) :
    lower r x h L ≤ kernel r x ∧ kernel r x ≤ lower r x h L + err r x h L := by
  let f := fun t : ℝ ↦ Real.exp (-x*t)*(Real.log t)^r
  have hnode (j : ℕ) : 1≤node h j := by unfold node; linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hh]
  have inc (j : ℕ) : node h (j+1) = node h j + h := by unfold node; push_cast; ring
  have hseg (j : ℕ) := segment (r:=r) hx (hnode j) (show node h j ≤ node h (j+1) by rw [inc]; linarith)
  have int (j : ℕ) : IntervalIntegrable f volume (node h j) (node h (j+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by rw [inc]; linarith)]
    exact (integrable r hx).mono_set fun t ht ↦ (hnode j).trans_lt ht.1
  have adj := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (f:=f) (a:=node h) (n:=L) (fun k _ ↦ int k)
  have first : node h 0=1 := by simp [node]
  rw [first] at adj
  have split : kernel r x = (∫ t in 1..node h L, f t) + ∫ t in Ioi (node h L), f t := by
    rw [intervalIntegral.integral_of_le (hnode L),←setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi ((integrable r hx).mono_set Ioc_subset_Ioi_self)
      ((integrable r hx).mono_set (Ioi_subset_Ioi (hnode L))), Ioc_union_Ioi_eq_Ioi (hnode L)]
    rfl
  have hl := Finset.sum_le_sum (s:=Finset.range L) fun j _ ↦ (hseg j).1
  have hu := Finset.sum_le_sum (s:=Finset.range L) fun j _ ↦ (hseg j).2
  change lower r x h L ≤ ∑ j ∈ Finset.range L, ∫ t in node h j..node h (j+1), f t at hl
  rw [adj] at hl
  have hstep (j : ℕ) : node h (j+1)-node h j=h := by rw [inc]; ring
  simp_rw [hstep] at hu
  rw [Finset.sum_sub_distrib,← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ (Real.log (node h j))^r)] at hu
  change (∑ j ∈ Finset.range L, ∫ t in node h j..node h (j+1), f t) - lower r x h L ≤ _ at hu
  rw [adj,first] at hu
  have tail0 : 0≤∫ t in Ioi (node h L), f t := setIntegral_nonneg measurableSet_Ioi
    fun t ht ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.log_nonneg ((hnode L).trans ht.le)) r)
  have tailB := tail_upper r hx (hnode L)
  change (∫ t in Ioi (node h L), f t) ≤ _ at tailB
  rw [split]
  constructor
  · linarith
  · unfold err; nlinarith [mul_nonneg hh (pow_nonneg (Real.log_nonneg (le_refl (1:ℝ))) r)]

def mesh (j : ℕ) : ℝ := 1/((j:ℝ)+1)^2
def steps (j : ℕ) := (j+1)^3

theorem mesh_nonneg (j : ℕ) : 0≤ mesh j := by unfold mesh; positivity

private theorem endpoint (j : ℕ) : node (mesh j) (steps j) = 1+((j:ℝ)+1) := by
  unfold node mesh steps
  push_cast; field_simp

theorem converges (r : ℕ) {x : ℝ} (hx : 0<x) :
    Tendsto (fun j ↦ err r x (mesh j) (steps j)) atTop (𝓝 0) := by
  have hz : Tendsto (fun j : ℕ ↦ (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hz' : Tendsto (fun j : ℕ ↦ 1+((j:ℝ)+1)) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 hz
  have inv := tendsto_inv_atTop_zero.comp hz
  have hs : Tendsto (fun j : ℕ ↦ mesh j*(Real.log (1+((j:ℝ)+1)))^r) atTop (𝓝 0) := by
    have hbig := (inv.add (inv.pow 2)).const_mul (r.factorial:ℝ)
    norm_num at hbig
    apply squeeze_zero (fun n ↦ mul_nonneg (mesh_nonneg n) (pow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])) _))
      (fun j ↦ ?_) hbig
    have hj : 0<1+((j:ℝ)+1) := by positivity
    have hh := Real.pow_div_factorial_le_exp (Real.log (1+((j:ℝ)+1)))
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) j])) r
    rw [Real.exp_log hj,div_le_iff₀ (by positivity)] at hh
    apply (mul_le_mul_of_nonneg_left hh (mesh_nonneg j)).trans_eq
    dsimp [Function.comp_def,mesh]; field_simp; ring
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 x hx
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 x hx
  have hh := ((h1.const_mul (1/x)).add (h0.const_mul (1/x^2))).const_mul (r.factorial:ℝ)
  norm_num at hh
  have he : Tendsto (tail r x) atTop (𝓝 0) := by
    apply hh.congr
    intro u; unfold tail; ring
  have H := hs.add (he.comp hz')
  simpa only [zero_add,Function.comp_apply,err,endpoint] using H

end
end BSDLogMomentQuadrature

import Interior

namespace FriendlyGaussian
open Real Set MeasureTheory

noncomputable def firstScore (γ x : ℝ) := -x^2 + log 2 + log (Q (γ+x))
noncomputable def firstPeak (γ : ℝ) := ⨆ x : ℝ, firstScore γ x

private theorem logQ_nonpos (z : ℝ) : log (Q z) ≤ 0 := by
  apply log_nonpos (Q_pos _).le
  rw [← Q_probability]; exact measureReal_le_one

private theorem max_exists (γ : ℝ) : ∃ v : ℝ, ∀ x, firstScore γ x ≤ firstScore γ v := by
  let R := |log (Q γ)|+2
  have hr : 2≤R := by dsimp [R]; linarith [abs_nonneg (log (Q γ))]
  have hz : (0:ℝ) ∈ Icc (-R) R := ⟨by linarith,by linarith⟩
  have qc : Continuous Q := continuous_iff_continuousAt.mpr (fun z => (Q_derivative z).continuousAt)
  have cont : Continuous (firstScore γ) := by
    unfold firstScore
    exact (by fun_prop : Continuous (fun x : ℝ => -x^2+log 2)).add
      ((qc.comp (continuous_const.add continuous_id)).log (fun _ => (Q_pos _).ne'))
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hz⟩ cont.continuousOn
  refine ⟨v,fun x => ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · exact hm hx
  apply le_trans _ (hm hz)
  have out : R≤|x| := by
    by_contra! h
    exact hx ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩
  have hsq := pow_le_pow_left₀ (show 0≤R by linarith) out 2
  rw [sq_abs] at hsq
  have h2 : -log (Q γ) ≤ R := by dsimp [R]; linarith [neg_le_abs (log (Q γ))]
  simp only [firstScore,add_zero]
  nlinarith [logQ_nonpos (γ+x), sq_nonneg (R-1)]

theorem firstPeak_attained (γ : ℝ) : ∃ v, firstPeak γ = firstScore γ v := by
  obtain ⟨v,hv⟩ := max_exists γ
  exact ⟨v,le_antisymm (ciSup_le hv) (le_ciSup ⟨_,forall_mem_range.mpr hv⟩ v)⟩

theorem firstScore_le_peak (γ x : ℝ) : firstScore γ x ≤ firstPeak γ := by
  obtain ⟨v,hv⟩ := max_exists γ
  exact le_ciSup ⟨_,forall_mem_range.mpr hv⟩ x

theorem firstPeak_strictAnti : StrictAnti firstPeak := by
  have qa : StrictAnti Q := strictAnti_of_deriv_neg (fun z => by
    rw [(Q_derivative z).deriv]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (exp_pos _)) (sqrt_pos.mpr pi_pos))
  intro γ η h
  obtain ⟨v,hv⟩ := firstPeak_attained η
  rw [hv]
  apply lt_of_lt_of_le _ (firstScore_le_peak γ v)
  unfold firstScore
  linarith [log_lt_log (Q_pos _) (qa (show γ+v<η+v by linarith))]

theorem firstPeak_concave : ConcaveOn ℝ univ firstPeak := by
  refine ⟨convex_univ,?_⟩
  intro γ _ η _ a b ha hb hab
  obtain ⟨v,hv⟩ := firstPeak_attained γ
  obtain ⟨w,hw⟩ := firstPeak_attained η
  rw [hv,hw]
  apply le_trans _ (firstScore_le_peak _ (a*v+b*w))
  have q := Q_log_concave.2 (mem_univ (γ+v)) (mem_univ (η+w)) ha hb hab
  have sq := (even_two.convexOn_pow (𝕜 := ℝ)).2 (mem_univ v) (mem_univ w) ha hb hab
  simp only [smul_eq_mul] at q sq ⊢
  rw [show a*(γ+v)+b*(η+w)=a*γ+b*η+(a*v+b*w) by ring] at q
  unfold firstScore
  nlinarith [congrArg (fun t : ℝ => t*log 2) hab]

noncomputable def firstSlope (γ v : ℝ) :=
  -2*v+(-exp (-(γ+v)^2)/√π)/Q (γ+v)

theorem firstPeak_tangent (γ v : ℝ) :
    firstPeak γ ≤ firstScore γ v + (firstSlope γ v)^2/4 := by
  obtain ⟨w,hw⟩ := firstPeak_attained γ
  rw [hw]
  have shift := Q_log_concave.comp_affineMap (AffineEquiv.constVAdd ℝ ℝ γ).toAffineMap
  have hc : ConcaveOn ℝ univ (fun x => log (Q (γ+x))) := by simpa [Function.comp_def] using shift
  have d := (((Q_derivative (γ+v)).comp v ((hasDerivAt_id v).const_add γ)).log (Q_pos _).ne').const_mul 2
  have t := FriendlyProfile.upper_tangent (hc.smul (c := 2) (by norm_num)) (by
    simpa only [smul_eq_mul,Pi.smul_def,Function.comp_def,id_eq,one_mul,mul_one] using d) w
  simp only [smul_eq_mul] at t
  unfold firstScore firstSlope
  nlinarith

theorem firstPeak_continuous : Continuous firstPeak :=
  continuousOn_univ.mp (firstPeak_concave.continuousOn isOpen_univ)

/-- A positive sample at the left endpoint and a negative tangent upper bound at
the right endpoint enclose the unique zero of the optimized first moment. -/
theorem critical_bracket {l u v w : ℝ} (hlu : l≤u) (hl : 0<firstScore l v)
    (hu : firstScore u w + (firstSlope u w)^2/4 < 0) :
    ∃ γ ∈ Ioo l u, firstPeak γ = 0 ∧ ∀ η, firstPeak η = 0 → η=γ := by
  have pos := hl.trans_le (firstScore_le_peak l v)
  have neg := (firstPeak_tangent u w).trans_lt hu
  obtain ⟨γ,hm,hγ⟩ := intermediate_value_Icc' hlu firstPeak_continuous.continuousOn
    (show (0:ℝ) ∈ Icc (firstPeak u) (firstPeak l) from ⟨neg.le,pos.le⟩)
  refine ⟨γ,⟨lt_of_le_of_ne hm.1 ?_,lt_of_le_of_ne hm.2 ?_⟩,hγ,fun η hη =>
    firstPeak_strictAnti.injective (hη.trans hγ.symm)⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- The numerical bracket is wide enough to contain the perturbations of the
critical parameter required in Assumption 1.5. -/
theorem critical_window {v w : ℝ} (hl : 0<firstScore 0.24841951 v)
    (hu : firstScore 0.24841959 w + (firstSlope 0.24841959 w)^2/4 < 0) :
    ∃ γ, firstPeak γ = 0 ∧ (∀ η, firstPeak η = 0 → η=γ) ∧
      Icc (γ-10^(-25:ℤ)) (γ+10^(-25:ℤ)) ⊆ Icc (0.24841950:ℝ) 0.24841960 := by
  obtain ⟨γ,hm,hγ,unique⟩ := critical_bracket (by norm_num) hl hu
  refine ⟨γ,hγ,unique,?_⟩
  intro ζ hz
  obtain ⟨low,high⟩ := hm
  obtain ⟨left,right⟩ := hz
  constructor <;> norm_num at * <;> linarith

theorem firstPeak_unique (γ : ℝ) : ∃! v, firstScore γ v = firstPeak γ := by
  obtain ⟨v,hv⟩ := firstPeak_attained γ
  refine ⟨v,hv.symm,fun w hw => ?_⟩
  have shift := Q_log_concave.comp_affineMap (AffineEquiv.constVAdd ℝ ℝ γ).toAffineMap
  have hc : ConcaveOn ℝ univ (fun x => log (Q (γ+x))) := by simpa [Function.comp_def] using shift
  have strict : StrictConcaveOn ℝ univ (firstScore γ) :=
    (((even_two.strictConvexOn_pow (by norm_num)).neg.add_const (log 2)).add_concaveOn hc)
  apply strict.eq_of_isMaxOn _ _ (mem_univ _) (mem_univ _)
  · exact fun t _ => (firstScore_le_peak γ t).trans_eq hw.symm
  · exact fun t _ => (firstScore_le_peak γ t).trans_eq hv

theorem overlap_half (z : ℝ) : overlap (1/2) z = (Q z)^2 := by
  have ha : aspect (1/2) = 1 := by norm_num [aspect]
  let g (x : ℝ) := overlap (1/2) x - (Q x)^2
  have hd (x : ℝ) : HasDerivAt g 0 x := by
    apply ((overlap_threshold (1/2) x).sub ((Q_derivative x).pow 2)).congr_deriv
    rw [ha,one_mul]; ring
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) z 0
  have f0 : overlap (1/2) 0 = 1/4 := by
    rw [overlap,ha,evaluator_eq (by norm_num)]
    simp [arctan_one]; field_simp
  change overlap (1/2) z - (Q z)^2 = overlap (1/2) 0 - (Q 0)^2 at he
  rw [f0,show Q 0=1/2 by simp [Q]] at he
  linarith

theorem center_score (γ x y : ℝ) :
    score γ (1/2) x y = 2*firstScore γ x+2*firstScore γ y := by
  unfold score scoreTerm firstScore
  rw [show (1:ℝ)-1/2=1/2 by norm_num,overlap_half,overlap_half,log_pow,log_pow,
    show (1:ℝ)/2=2⁻¹ by ring,binEntropy_two_inv]
  ring

theorem endpoint_score (γ x y : ℝ) :
    score γ 0 x y = -2*x^2+2*firstScore γ y := by
  have ho (t : ℝ) : overlap 1 t=Q t := by simp [overlap,aspect,F]
  simp [score,scoreTerm,firstScore,ho]; ring

theorem score_symmetry (γ b x y : ℝ) : score γ (1-b) y x = score γ b x y := by
  simp [score,binEntropy,sub_sub_cancel]; ring

theorem candidate_scores (γ : ℝ) :
    ∃ v, (∀ w, firstScore γ w = firstPeak γ ↔ w=v) ∧
      score γ 0 0 v = 2*firstPeak γ ∧ score γ (1/2) v v = 4*firstPeak γ ∧
      (∀ x y, score γ (1/2) x y = 4*firstPeak γ ↔ x=v ∧ y=v) := by
  obtain ⟨v,hv,hu⟩ := firstPeak_unique γ
  refine ⟨v,fun w => ⟨hu w,fun e => e ▸ hv⟩,?_,?_,?_⟩
  · rw [endpoint_score,hv]; ring
  · rw [center_score,hv]; ring
  · intro x y
    rw [center_score]
    constructor
    · intro h
      have hx := firstScore_le_peak γ x
      have hy := firstScore_le_peak γ y
      exact ⟨hu x (by linarith),hu y (by linarith)⟩
    · rintro ⟨rfl,rfl⟩; rw [hv]; ring

/-- Near zero overlap every threshold pair is strictly below the endpoint
optimum. The two scalar comparisons are those checked in boundary.py. -/
theorem near_endpoint_strict {γ b δ R : ℝ} (hb : 0<b) (hδ : b≤δ) (hhalf : δ≤1/2)
    (hR : |γ|+1≤R) (hq : 0<Q R) (hlog : log δ+log (Q R)≤ -1)
    (htest : √δ*(1-log δ-log (Q R)) < (1-δ)*(exp (-(R^2)/(1-δ))/π))
    (hfar : 2*log 2+2*binEntropy δ-2 < 2*firstPeak γ) (x y : ℝ) :
    score γ b x y < 2*firstPeak γ := by
  have h1 : δ<1 := by linarith
  have b1 := hδ.trans_lt h1
  by_cases hy : |y|≤1
  · have hz := (abs_add_le γ y).trans (by linarith : |γ|+|y|≤R)
    have bd := boundary_score_lt hb hδ h1 hz hq hlog htest x y (γ+x)
    have he : binEntropy b = -b*log b-(1-b)*log (1-b) := by simp [binEntropy]; ring
    unfold score scoreTerm
    rw [he]
    have peak := firstScore_le_peak γ y
    unfold firstScore at peak
    linarith
  · have ysq : 1≤y^2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) (le_of_lt (lt_of_not_ge hy)) 2
      simpa using h
    have lp (s : ℝ) (hs : 0<s) (hs' : s<1) (z : ℝ) : log (overlap s z) ≤ 0 := by
      apply log_nonpos (overlap_pos hs hs' _).le
      rw [← joint_eq_overlap hs hs'.le]; exact measureReal_le_one
    have e := binEntropy_strictMonoOn.monotoneOn
      (show b ∈ Icc 0 (2:ℝ)⁻¹ from ⟨hb.le,by linarith⟩)
      (show δ ∈ Icc 0 (2:ℝ)⁻¹ from ⟨hb.le.trans hδ,by linarith⟩) hδ
    have t₁ := mul_nonpos_of_nonneg_of_nonpos hb.le (lp b hb b1 (γ+x))
    have t₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr b1.le)
      (lp (1-b) (sub_pos.mpr b1) (by linarith) (γ+y))
    unfold score scoreTerm
    nlinarith [sq_nonneg x]

#print axioms candidate_scores
#print axioms near_endpoint_strict
#print axioms critical_window
end FriendlyGaussian

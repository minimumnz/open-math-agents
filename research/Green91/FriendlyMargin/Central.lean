import Curvature
namespace FriendlyGaussian
open Real Set Filter
open scoped Topology

private def line (a b t : ℝ) := a+t*(b-a)

private theorem line_deriv (a b t : ℝ) : HasDerivAt (line a b) (b-a) t := by
  change HasDerivAt (fun x => a+x*(b-a)) (b-a) t
  simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const (b-a)).const_add a

private theorem line_mem {a b l r t : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r)
    (ht : t ∈ Icc 0 1) : line a b t ∈ Icc l r := by
  have h := (convex_Icc l r (𝕜 := ℝ)) ha hb (sub_nonneg.mpr ht.2) ht.1
    (show (1-t)+t=1 by ring)
  simpa only [smul_eq_mul,show (1-t)*a+t*b=line a b t by unfold line; ring] using h

/-- Within the central rectangle, reflection about the central overlap strictly
improves any point that is different from its reflection by taking their midpoint. -/
theorem central_midpoint {γ l L R b x y : ℝ} (hl : 0<l) (hb : b∈Icc l (1-l))
    (hx : x∈Icc L R) (hy : y∈Icc L R) (ne : b≠1/2 ∨ x≠y)
    (bounds : ∀ s∈Icc l (1-l), ∀ v∈Icc L R, Gxx s (γ+v)<0 ∧
      Gbb s (γ+v)-(Gbx s (γ+v))^2/Gxx s (γ+v)<4) :
    score γ b x y < 4*firstPeak γ := by
  let B := line b (1-b)
  let X := line x y
  let Y := line y x
  let db := (1-b)-b
  let dx := y-x
  let dy := x-y
  let f (t : ℝ) := score γ (B t) (X t) (Y t)
  let slope (t : ℝ) := scoreSlope γ db dx dy (B t) (X t) (Y t)
  have hB (t : ℝ) : HasDerivAt B db t := line_deriv _ _ _
  have hX (t : ℝ) : HasDerivAt X dx t := line_deriv _ _ _
  have hY (t : ℝ) : HasDerivAt Y dy t := line_deriv _ _ _
  have symm_mem {s : ℝ} (hs : s ∈ Icc l (1-l)) : 1-s ∈ Icc l (1-l) :=
    ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have bm {t : ℝ} (ht : t∈Icc 0 1) : B t ∈ Icc l (1-l) := line_mem hb (symm_mem hb) ht
  have op {t : ℝ} (ht : t∈Icc 0 1) : B t ∈ Ioo 0 1 :=
    ⟨hl.trans_le (bm ht).1,by linarith [(bm ht).2]⟩
  have first (t : ℝ) (ht : B t ∈ Ioo 0 1) : HasDerivAt f (slope t) t :=
    score_path γ (hB t) (hX t) (hY t) ht.1 ht.2
  have conc : StrictConcaveOn ℝ (Icc 0 1) f := by
    apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
    · exact fun t ht => (first t (op ht)).continuousAt.continuousWithinAt
    · intro t ht
      have mem : t ∈ Icc 0 1 := interior_subset ht
      have rat := op mem
      have near : ∀ᶠ u in 𝓝 t, B u ∈ Ioo 0 1 := (hB t).continuousAt (Ioo_mem_nhds rat.1 rat.2)
      have eq : deriv f =ᶠ[𝓝 t] slope :=
        near.mono (fun u hu => (first u hu).deriv)
      change deriv (deriv f) t < 0
      rw [eq.deriv_eq,(score_slope_path γ (hB t) (hX t) (hY t) rat.1 rat.2).deriv]
      have k := bounds _ (bm mem) _ (line_mem hx hy mem)
      have j := bounds _ (symm_mem (bm mem)) _ (line_mem hy hx mem)
      apply scoreCurvature_neg rat.1 rat.2 k.1 j.1 k.2 j.2
      rcases ne with n|n
      · right; right; dsimp [db]; intro e; apply n; linarith
      · left; exact sub_ne_zero.mpr (Ne.symm n)
  have mid := conc.2 (show (0:ℝ)∈Icc 0 1 by constructor <;> norm_num)
    (show (1:ℝ)∈Icc 0 1 by constructor <;> norm_num) zero_ne_one
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  have f0 : f 0=score γ b x y := by simp [f,B,X,Y,line]
  have f1 : f 1=score γ b x y := by simpa [f,B,X,Y,line] using score_symmetry γ b x y
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,f0,f1] at mid
  have mB : B (1/2)=1/2 := by dsimp [B,line]; ring
  change _ < score γ (B (1/2)) (X (1/2)) (Y (1/2)) at mid
  rw [mB,center_score] at mid
  linarith [firstScore_le_peak γ (X (1/2)),firstScore_le_peak γ (Y (1/2))]

noncomputable def thresholdSlope (γ s x : ℝ) :=
  -4*x+2*s*(fz s (γ+x)/overlap s (γ+x))

private theorem threshold_restrict {γ s L R : ℝ} (hs : 0<s) (hs' : s<1) (hLR : L≤R)
    (hL : 0≤thresholdSlope γ s L) (hR : thresholdSlope γ s R≤0) (x : ℝ) :
    ∃ v∈Icc L R, scoreTerm γ s s x ≤ scoreTerm γ s s v := by
  have hd (v : ℝ) : HasDerivAt (scoreTerm γ s s) (thresholdSlope γ s v) v := by
    have h := term_path γ (hasDerivAt_const v s) (hasDerivAt_id v) hs hs'
    change HasDerivAt (fun x => scoreTerm γ s s x) _ v
    simpa [scoreTerm,termSlope,thresholdSlope] using h
  have shift := (overlap_log_concave hs hs').comp_affineMap (AffineEquiv.constVAdd ℝ ℝ γ).toAffineMap
  have hc : ConcaveOn ℝ univ (fun x => log (overlap s (γ+x))) := by simpa [Function.comp_def] using shift
  have quad : ConcaveOn ℝ univ (fun x : ℝ => -2*x^2) := by
    simpa [Pi.smul_def,Pi.neg_def,smul_eq_mul] using
      ((even_two.convexOn_pow (𝕜 := ℝ)).neg.smul (c := 2) (by norm_num))
  have conc : ConcaveOn ℝ univ (scoreTerm γ s s) :=
    quad.add (hc.smul (show 0≤2*s by positivity))
  by_cases left : x<L
  · refine ⟨L,⟨le_rfl,hLR⟩,?_⟩
    have h := conc.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) left (hd L)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr left)] at h
    nlinarith [mul_nonneg hL (sub_nonneg.mpr left.le)]
  by_cases right : R<x
  · refine ⟨R,⟨hLR,le_rfl⟩,?_⟩
    have h := conc.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) right (hd R)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr right)] at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hR (sub_nonneg.mpr right.le)]
  exact ⟨x,⟨le_of_not_gt left,le_of_not_gt right⟩,le_rfl⟩

/-- For all real thresholds and every central overlap, the cell curvature
bounds and two face slope tests imply the exact maximum and equality cases. -/
theorem central_optimum {γ l L R : ℝ} (hl : 0<l) (hLR : L≤R)
    (faces : ∀ s∈Icc l (1-l), 0≤thresholdSlope γ s L ∧ thresholdSlope γ s R≤0)
    (bounds : ∀ s∈Icc l (1-l), ∀ v∈Icc L R, Gxx s (γ+v)<0 ∧
      Gbb s (γ+v)-(Gbx s (γ+v))^2/Gxx s (γ+v)<4) :
    ∃ v, firstScore γ v = firstPeak γ ∧
      ∀ b∈Icc l (1-l), ∀ x y, score γ b x y ≤ 4*firstPeak γ ∧
        (score γ b x y = 4*firstPeak γ ↔ b=1/2 ∧ x=v ∧ y=v) := by
  obtain ⟨v,hv,_,_,center⟩ := candidate_scores γ
  refine ⟨v,(hv v).mpr rfl,?_⟩
  intro b hb x y
  by_cases half : b=1/2
  · subst b
    refine ⟨?_,by simpa using center x y⟩
    rw [center_score]
    linarith [firstScore_le_peak γ x,firstScore_le_peak γ y]
  have hb' : 1-b ∈ Icc l (1-l) := ⟨by linarith [hb.2],by linarith [hb.1]⟩
  have pos := hl.trans_le hb.1
  have pos' := hl.trans_le hb'.1
  obtain ⟨v₁,h₁,up₁⟩ := threshold_restrict pos (by linarith) hLR (faces b hb).1 (faces b hb).2 x
  obtain ⟨v₂,h₂,up₂⟩ := threshold_restrict pos' (by linarith) hLR (faces _ hb').1 (faces _ hb').2 y
  have str := central_midpoint hl hb h₁ h₂ (Or.inl half) bounds
  have below : score γ b x y < 4*firstPeak γ := by unfold score at str ⊢; linarith
  exact ⟨below.le,⟨fun h => (below.ne h).elim,fun h => (half h.1).elim⟩⟩

/-- At the central optimizer, the actual second derivative in every nonzero
affine direction is negative. -/
theorem central_second_derivative {γ L R v db dx dy : ℝ} (hLR : L≤R)
    (hv : firstScore γ v = firstPeak γ)
    (faces : 0≤thresholdSlope γ (1/2) L ∧ thresholdSlope γ (1/2) R≤0)
    (bounds : ∀ w∈Icc L R, Gxx (1/2) (γ+w)<0 ∧
      Gbb (1/2) (γ+w)-(Gbx (1/2) (γ+w))^2/Gxx (1/2) (γ+w)<4)
    (ne : dx≠0 ∨ dy≠0 ∨ db≠0) :
    deriv^[2] (fun t => score γ (1/2+t*db) (v+t*dx) (v+t*dy)) 0 < 0 := by
  obtain ⟨w,hw,up⟩ := threshold_restrict (by norm_num) (by norm_num) hLR faces.1 faces.2 v
  have sc : score γ (1/2) v v ≤ score γ (1/2) w w := by
    unfold score
    rw [show (1:ℝ)-1/2=1/2 by norm_num]
    linarith
  simp only [center_score,hv] at sc
  obtain ⟨u,hu,unique⟩ := firstPeak_unique γ
  have hwv : w=v := (unique w (by linarith [firstScore_le_peak γ w])).trans (unique v hv).symm
  have k := bounds v (hwv ▸ hw)
  let B (t : ℝ) := 1/2+t*db
  let X (t : ℝ) := v+t*dx
  let Y (t : ℝ) := v+t*dy
  have dB (t : ℝ) : HasDerivAt B db t := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const db).const_add (1/2)
  have dX (t : ℝ) : HasDerivAt X dx t := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const dx).const_add v
  have dY (t : ℝ) : HasDerivAt Y dy t := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const dy).const_add v
  have ok : B 0 ∈ Ioo 0 1 := by norm_num [B,mem_Ioo]
  have near : ∀ᶠ t in 𝓝 0, B t ∈ Ioo 0 1 := (dB 0).continuousAt (Ioo_mem_nhds ok.1 ok.2)
  have eq : deriv (fun t => score γ (B t) (X t) (Y t)) =ᶠ[𝓝 0]
      (fun t => scoreSlope γ db dx dy (B t) (X t) (Y t)) :=
    near.mono fun t ht => (score_path γ (dB t) (dX t) (dY t) ht.1 ht.2).deriv
  change deriv (deriv (fun t => score γ (B t) (X t) (Y t))) 0 < 0
  rw [eq.deriv_eq,(score_slope_path γ (dB 0) (dX 0) (dY 0) ok.1 ok.2).deriv]
  simp only [B,X,Y,zero_mul,add_zero]
  have k' := k
  rw [show (1:ℝ)/2 = 1-(1/2) by norm_num] at k'
  exact scoreCurvature_neg (by norm_num) (by norm_num) k.1 k'.1 k.2 k'.2 ne

#print axioms central_optimum
#print axioms central_second_derivative
end FriendlyGaussian

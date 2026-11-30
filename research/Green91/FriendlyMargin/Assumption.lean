import Central
import Mesh
import EndpointNumbers
import CriticalNumbers

/-! The numerical interface and the variational conclusion of MSS Assumption 1.5. -/
namespace FriendlyGaussian
open Real Set

abbrev gammaLo : ℝ := 0.24841950
abbrev gammaHi : ℝ := 0.24841960
abbrev delta : ℝ := 0.000001
abbrev cutoff : ℝ := -0.0000003

/-- Each interval comparison uses a pair of test thresholds, or one test
threshold when the first nonpositive summand has been discarded. -/
structure NumericalBounds : Prop where
  partitions : ∃ p, readPartitions = .ok p ∧
    p.reduced.All (fun l u _ w => 2*log 2+2*binEntropy u+tangentBound gammaLo (1-l) (1-u) w
      < cutoff) delta 0.001 ∧
    p.full.All (fun l u v w => 2*log 2+2*binEntropy u+
      tangentBound gammaLo u l v+tangentBound gammaLo (1-l) (1-u) w < cutoff) 0.001 0.49
  cellFaces : ∀ (i : Fin 20) γ, γ∈Icc gammaLo gammaHi → ∀ s∈gridCell 490 i,
    0≤thresholdSlope γ s (-0.46) ∧ thresholdSlope γ s (-0.43)≤0
  cellCurvature : ∀ (i : Fin 20) (j : Fin 30) γ, γ∈Icc gammaLo gammaHi →
    ∀ s∈gridCell 490 i, ∀ v∈gridCell (-460) j,
    Gxx s (γ+v)<0 ∧ Gbb s (γ+v)-(Gbx s (γ+v))^2/Gxx s (γ+v)<4

private theorem overlap_cell {s : ℝ} (hs : s∈Icc 0.49 (1-0.49)) :
    ∃ i : Fin 20, s∈gridCell 490 i := by
  apply grid_cover 20 (by norm_num)
  norm_num at hs ⊢; exact hs

private theorem threshold_cell {v : ℝ} (hv : v∈Icc (-0.46) (-0.43)) :
    ∃ j : Fin 30, v∈gridCell (-460) j := by
  apply grid_cover 30 (by norm_num)
  norm_num at hv ⊢; exact hv

def scoreValues (γ l u : ℝ) : Set ℝ := {s | ∃ b∈Icc l u, ∃ x y, score γ b x y=s}

/-- Attainment strengthens the two supremum identities. The direction
derivative uses the actual score along affine lines through the maximizer. -/
structure VariationalConclusion (γ v : ℝ) : Prop where
  firstOptimizer : ∀ w, firstScore γ w=firstPeak γ ↔ w=v
  endpoint : IsGreatest (scoreValues γ 0 0.001) (2*firstPeak γ)
  interior : IsGreatest (scoreValues γ 0.001 0.999) (4*firstPeak γ)
  uniqueInterior : ∀ b∈Icc 0.001 0.999, ∀ x y,
    score γ b x y=4*firstPeak γ ↔ b=1/2 ∧ x=v ∧ y=v
  curvature : ∀ db dx dy : ℝ, dx≠0 ∨ dy≠0 ∨ db≠0 →
    deriv^[2] (fun t => score γ (1/2+t*db) (v+t*dx) (v+t*dy)) 0 < 0

theorem certified_near_zero {γ b : ℝ} (mem : γ∈Icc gammaLo gammaHi) (hb : 0<b) (hu : b≤delta)
    (x y : ℝ) : score γ b x y < 2*firstPeak γ := by
  have hr : |γ|+1≤1.25 := by
    rw [abs_of_nonneg ((by norm_num [gammaLo] : 0≤gammaLo).trans mem.1)]
    exact (add_le_add_left mem.2 1).trans (by norm_num [gammaHi])
  apply near_endpoint_strict hb hu (by norm_num) hr (Q_pos _) endpoint_log_numeric endpoint_loss_numeric _ x y
  have floor := (firstScore_le_peak gammaHi (-0.4451833)).trans (firstPeak_strictAnti.antitone mem.2)
  have low₄ : cutoff<4*firstPeak γ := peak_lower_numeric.trans_le (mul_le_mul_of_nonneg_left floor (by norm_num))
  exact endpoint_far_numeric.trans (by dsimp [cutoff] at low₄; linarith)

theorem variational_conclusion (h : NumericalBounds) {γ : ℝ} (mem : γ∈Icc gammaLo gammaHi) :
    ∃ v, VariationalConclusion γ v := by
  obtain ⟨p,_,smallChecks,fullChecks⟩ := h.partitions
  have floor := (firstScore_le_peak gammaHi (-0.4451833)).trans (firstPeak_strictAnti.antitone mem.2)
  have low₄ : cutoff<4*firstPeak γ := peak_lower_numeric.trans_le (mul_le_mul_of_nonneg_left floor (by norm_num))
  have low₂ : cutoff<2*firstPeak γ := by dsimp [cutoff] at low₄ ⊢; linarith
  have faces (s : ℝ) (hs : s∈Icc 0.49 (1-0.49)) := (overlap_cell hs).choose_spec
  have edge (s : ℝ) (hs : s∈Icc 0.49 (1-0.49)) :=
    h.cellFaces _ γ mem s (faces s hs)
  have curve (s : ℝ) (hs : s∈Icc 0.49 (1-0.49)) (v : ℝ) (hv : v∈Icc (-0.46) (-0.43)) :=
    h.cellCurvature _ _ γ mem s (faces s hs) v (threshold_cell hv).choose_spec
  obtain ⟨v,hv,central⟩ := central_optimum (by norm_num : (0:ℝ)<0.49)
    (by norm_num : (-0.46:ℝ)≤ -0.43) edge curve
  obtain ⟨v',unique⟩ := firstPeak_unique γ
  have same := unique.2 v hv
  subst v'
  have first (w : ℝ) : firstScore γ w=firstPeak γ ↔ w=v :=
    ⟨unique.2 w,fun e => e ▸ hv⟩
  have outer (b : ℝ) (hb : b∈Icc 0.001 0.49) (x y : ℝ) : score γ b x y < cutoff := by
    obtain ⟨l,u,s,r,hl,lb,bu,hu,box⟩ := p.full.cover fullChecks hb
    exact (certified_box_bound (lt_of_lt_of_le (by norm_num) hl) lb bu (hu.trans (by norm_num)) mem.1 s r x y).trans_lt box
  have middle (b : ℝ) (hb : b∈Icc 0.001 0.999) (x y : ℝ) :
      score γ b x y ≤ 4*firstPeak γ ∧
      (score γ b x y=4*firstPeak γ ↔ b=1/2 ∧ x=v ∧ y=v) := by
    by_cases left : b<0.49
    · have lt := (outer _ ⟨hb.1,left.le⟩ x y).trans low₄
      exact ⟨lt.le,⟨fun e => (lt.ne e).elim,fun e => by linarith [e.1]⟩⟩
    by_cases right : 1-0.49<b
    · have lt := (outer (1-b) ⟨by linarith [hb.2],by linarith⟩ y x).trans low₄
      rw [score_symmetry] at lt
      exact ⟨lt.le,⟨fun e => (lt.ne e).elim,fun e => by linarith [e.1]⟩⟩
    exact central _ ⟨le_of_not_gt left,le_of_not_gt right⟩ x y
  refine ⟨v,first,⟨?_,?_⟩,⟨?_,?_⟩,fun b hb x y => (middle b hb x y).2,?_⟩
  · refine ⟨0,by constructor <;> norm_num,0,v,?_⟩
    rw [endpoint_score,hv]; ring
  · rintro _ ⟨b,hb,x,y,rfl⟩
    rcases eq_or_lt_of_le hb.1 with eq|pos
    · subst b; rw [endpoint_score]; nlinarith [sq_nonneg x,firstScore_le_peak γ y]
    by_cases small : b≤delta
    · exact (certified_near_zero mem pos small x y).le
    obtain ⟨l,u,_,w,hl,lb,bu,hu,box⟩ := p.reduced.cover smallChecks ⟨le_of_not_ge small,hb.2⟩
    exact ((reduced_box_bound (lt_of_lt_of_le (by norm_num [delta]) hl) lb bu (hu.trans (by norm_num)) mem.1 w x y).trans_lt box).le.trans low₂.le
  · refine ⟨1/2,by constructor <;> norm_num,v,v,?_⟩
    rw [center_score,hv]; ring
  · rintro _ ⟨b,hb,x,y,rfl⟩; exact (middle b hb x y).1
  · intro db dx dy ne
    have half : (1/2:ℝ)∈Icc 0.49 (1-0.49) := by constructor <;> norm_num
    exact central_second_derivative (by norm_num) hv (edge _ half) (curve _ half) ne

theorem VariationalConclusion.suprema {γ v : ℝ} (h : VariationalConclusion γ v) :
    sSup (scoreValues γ 0 0.001)=2*firstPeak γ ∧
      sSup (scoreValues γ 0.001 0.999)=4*firstPeak γ := ⟨h.endpoint.csSup_eq,h.interior.csSup_eq⟩

/-- The calibrated critical parameter exists and is unique with no interval-oracle hypothesis. -/
theorem certified_critical_parameter :
    ∃ c∈Ioo (0.24841951:ℝ) 0.24841959, firstPeak c=0 ∧ ∀ η, firstPeak η=0 → η=c :=
  critical_bracket (by norm_num) critical_low_numeric critical_high_numeric

theorem assumption_1_5 (h : NumericalBounds) :
    ∃ c, firstPeak c=0 ∧ (∀ η, firstPeak η=0 → η=c) ∧
      ∀ γ∈Icc (c-10^(-25:ℤ)) (c+10^(-25:ℤ)), ∃ v, VariationalConclusion γ v := by
  obtain ⟨c,hc,unique,win⟩ := critical_window critical_low_numeric critical_high_numeric
  exact ⟨c,hc,unique,fun _ hm => variational_conclusion h (win hm)⟩

#print axioms certified_critical_parameter
#print axioms assumption_1_5
end FriendlyGaussian

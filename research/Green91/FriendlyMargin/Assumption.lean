import CentralEnclosures
import Mesh
import EndpointInterval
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
    p.full.All (fun l u v w => 2*log 2+2*binEntropy u+
      tangentBound gammaLo u l v+tangentBound gammaLo (1-l) (1-u) w < cutoff) 0.001 0.49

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

/-- The first supremum identity in Assumption 1.5, including attainment at zero. -/
theorem certified_endpoint_optimum {γ : ℝ} (mem : γ∈Icc gammaLo gammaHi) :
    IsGreatest (scoreValues γ 0 0.001) (2*firstPeak γ) := by
  obtain ⟨v,hv⟩ := firstPeak_attained γ
  constructor
  · refine ⟨0,by constructor <;> norm_num,0,v,?_⟩
    rw [endpoint_score,← hv]; ring
  · rintro _ ⟨b,hb,x,y,rfl⟩
    rcases eq_or_lt_of_le hb.1 with e|pos
    · subst b; rw [endpoint_score]; nlinarith [firstScore_le_peak γ y,sq_nonneg x]
    exact (full_endpoint_strict mem pos hb.2 x y).le

/-- The full central assertion is independent of the outer partition witnesses. -/
theorem certified_central_optimum {γ : ℝ} (mem : γ∈Icc gammaLo gammaHi) :
    ∃ v, firstScore γ v = firstPeak γ ∧
      (∀ b∈Icc 0.49 0.51, ∀ x y, score γ b x y ≤ 4*firstPeak γ ∧
        (score γ b x y = 4*firstPeak γ ↔ b=1/2 ∧ x=v ∧ y=v)) ∧
      ∀ db dx dy : ℝ, dx≠0 ∨ dy≠0 ∨ db≠0 →
        deriv^[2] (fun t => score γ (1/2+t*db) (v+t*dx) (v+t*dy)) 0 < 0 := by
  have edge (s : ℝ) (hs : s∈Icc 0.49 (1-0.49)) := CentralEnclosure.face_bounds mem hs
  have curve (s : ℝ) (hs : s∈Icc 0.49 (1-0.49)) (v : ℝ) (hv : v∈Icc (-0.46) (-0.43)) :=
    CentralEnclosure.curvature_bounds mem hs hv
  obtain ⟨v,hv,central⟩ := central_optimum (by norm_num : (0:ℝ)<0.49)
    (by norm_num : (-0.46:ℝ)≤ -0.43) edge curve
  have half : (1/2:ℝ)∈Icc 0.49 (1-0.49) := by constructor <;> norm_num
  refine ⟨v,hv,?_,fun _ _ _ ne =>
    central_second_derivative (by norm_num) hv (edge _ half) (curve _ half) ne⟩
  rwa [show (0.51:ℝ)=1-0.49 by norm_num]

def outerTest (l u v w : ℝ) : Prop :=
  2*log 2+2*binEntropy u+tangentBound gammaLo u l v+tangentBound gammaLo (1-l) (1-u) w < cutoff

theorem variational_conclusion_of_mesh {mesh : Mesh}
    (fullChecks : mesh.All outerTest 0.001 0.49) {γ : ℝ} (mem : γ∈Icc gammaLo gammaHi) :
    ∃ v, VariationalConclusion γ v := by
  have floor := (firstScore_le_peak gammaHi (-0.4451833)).trans (firstPeak_strictAnti.antitone mem.2)
  have low₄ : cutoff<4*firstPeak γ := peak_lower_numeric.trans_le (mul_le_mul_of_nonneg_left floor (by norm_num))
  obtain ⟨v,hv,central,hessian⟩ := certified_central_optimum mem
  obtain ⟨v',unique⟩ := firstPeak_unique γ
  have same := unique.2 v hv
  subst v'
  have first (w : ℝ) : firstScore γ w=firstPeak γ ↔ w=v :=
    ⟨unique.2 w,fun e => e ▸ hv⟩
  have outer (b : ℝ) (hb : b∈Icc 0.001 0.49) (x y : ℝ) : score γ b x y < cutoff := by
    obtain ⟨l,u,s,r,hl,lb,bu,hu,box⟩ := mesh.cover fullChecks hb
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
    exact central _ ⟨le_of_not_gt left,by linarith⟩ x y
  refine ⟨v,first,certified_endpoint_optimum mem,⟨?_,?_⟩,fun b hb x y => (middle b hb x y).2,?_⟩
  · refine ⟨1/2,by constructor <;> norm_num,v,v,?_⟩
    rw [center_score,hv]; ring
  · rintro _ ⟨b,hb,x,y,rfl⟩; exact (middle b hb x y).1
  · exact hessian

theorem variational_conclusion (h : NumericalBounds) {γ : ℝ} (mem : γ∈Icc gammaLo gammaHi) :
    ∃ v, VariationalConclusion γ v := by
  obtain ⟨p,_,fullChecks⟩ := h.partitions
  exact variational_conclusion_of_mesh (mesh := p.full) fullChecks mem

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

#print axioms certified_endpoint_optimum
#print axioms certified_central_optimum
#print axioms certified_critical_parameter
#print axioms assumption_1_5
end FriendlyGaussian

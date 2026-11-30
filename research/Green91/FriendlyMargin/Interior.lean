import TailConcavity
import Profile

namespace FriendlyGaussian
open Real Set MeasureTheory

noncomputable def scoreTerm (γ s w x : ℝ) :=
  -2*x^2 + 2*w*log (overlap s (γ+x))

noncomputable def score (γ b x y : ℝ) :=
  2*log 2 + 2*binEntropy b + scoreTerm γ b b x + scoreTerm γ (1-b) (1-b) y

theorem overlap_antitone {s : ℝ} (hs : 0<s) (h1 : s≤1) : Antitone (overlap s) := by
  intro z w hzw
  rw [← joint_eq_overlap hs h1, ← joint_eq_overlap hs h1]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro p hp
  exact ⟨hzw.trans hp.1,hzw.trans hp.2⟩

private theorem term_box {s u w l γ₀ γ : ℝ} (hs : 0<s) (hsu : s≤u) (hu : u<1)
    (hl : 0≤l) (hlw : l≤w) (hg : γ₀≤γ) (x : ℝ) :
    scoreTerm γ s w x ≤ scoreTerm γ₀ u l x := by
  have hsu' := (overlap_strictMonoOn (γ+x)).monotoneOn
    (show s ∈ Ioo 0 1 from ⟨hs,hsu.trans_lt hu⟩)
    (show u ∈ Ioo 0 1 from ⟨hs.trans_le hsu,hu⟩) hsu
  have hh := log_le_log (overlap_pos hs (hsu.trans_lt hu) _) (hsu'.trans
    (overlap_antitone (hs.trans_le hsu) hu.le (show γ₀+x ≤ γ+x by linarith)))
  have lp : log (overlap s (γ+x)) ≤ 0 := by
    apply log_nonpos (overlap_pos hs (hsu.trans_lt hu) _).le
    rw [← joint_eq_overlap hs (hsu.trans hu.le)]
    exact measureReal_le_one
  unfold scoreTerm
  linarith [mul_le_mul_of_nonpos_right hlw lp, mul_le_mul_of_nonneg_left hh hl]

theorem score_box {l b u γ₀ γ : ℝ} (hl : 0<l) (hlb : l≤b) (hbu : b≤u) (hu : u≤1/2)
    (hg : γ₀≤γ) (x y : ℝ) :
    score γ b x y ≤ 2*log 2 + 2*binEntropy u + scoreTerm γ₀ u l x + scoreTerm γ₀ (1-l) (1-u) y := by
  have hb := hl.trans_le hlb
  have ent := binEntropy_strictMonoOn.monotoneOn
    (show b ∈ Icc 0 (2:ℝ)⁻¹ from ⟨hb.le,by linarith⟩)
    (show u ∈ Icc 0 (2:ℝ)⁻¹ from ⟨(hb.trans_le hbu).le,by linarith⟩) hbu
  have f := term_box hb hbu (by linarith) hl.le hlb hg x
  have g := term_box (show 0<1-b by linarith) (show 1-b≤1-l by linarith)
    (by linarith) (show 0≤1-u by linarith) (show 1-u≤1-b by linarith) hg y
  unfold score
  linarith

noncomputable def logSlope (γ s w v : ℝ) :=
  2*w*((-2*exp (-(γ+v)^2)*Q (aspect s*(γ+v))/√π)/overlap s (γ+v))

noncomputable def tangentBound (γ s w v : ℝ) :=
  scoreTerm γ s w v + (logSlope γ s w v - 4*v)^2/8

/-- The candidate v is arbitrary. Its numerical selection never enters the proof. -/
theorem tangent_bound {γ s w : ℝ} (hs : 0<s) (h1 : s<1)
    (hw : 0≤w) (v x : ℝ) :
    scoreTerm γ s w x ≤ tangentBound γ s w v := by
  have dz := (overlap_threshold s (γ+v)).comp v ((hasDerivAt_id v).const_add γ)
  have hd := (dz.log (overlap_pos hs h1 _).ne').const_mul (2*w)
  have shift := (overlap_log_concave hs h1).comp_affineMap
    (AffineEquiv.constVAdd ℝ ℝ γ).toAffineMap
  have hc : ConcaveOn ℝ univ (fun x => log (overlap s (γ+x))) := by
    simpa [Function.comp_def] using shift
  apply FriendlyProfile.upper_tangent (hc.smul (show 0≤2*w by positivity)) _ x
  simpa [logSlope,Function.comp_def] using hd

theorem certified_box_bound {l b u γ₀ γ : ℝ} (hl : 0<l) (hlb : l≤b) (hbu : b≤u)
    (hu : u≤1/2) (hg : γ₀≤γ) (v₁ v₂ x y : ℝ) :
    score γ b x y ≤ 2*log 2 + 2*binEntropy u +
      tangentBound γ₀ u l v₁ + tangentBound γ₀ (1-l) (1-u) v₂ := by
  calc _ ≤ _ := score_box hl hlb hbu hu hg x y
       _ ≤ _ := by
         have h := tangent_bound (hl.trans_le (hlb.trans hbu)) (by linarith) hl.le v₁ x (γ := γ₀)
         have k := tangent_bound (show 0<1-l by linarith) (by linarith)
           (show 0≤1-u by linarith) v₂ y (γ := γ₀)
         linarith

/-- On the six intervals closest to the endpoint, discarding the first
nonpositive term gives the simpler bound used by the boundary verifier. -/
theorem reduced_box_bound {l b u γ₀ γ : ℝ} (hl : 0<l) (hlb : l≤b) (hbu : b≤u)
    (hu : u≤1/2) (hg : γ₀≤γ) (v x y : ℝ) :
    score γ b x y ≤ 2*log 2 + 2*binEntropy u + tangentBound γ₀ (1-l) (1-u) v := by
  have box := score_box hl hlb hbu hu hg x y
  have hpos := hl.trans_le (hlb.trans hbu)
  have h1 : u<1 := by linarith
  have lp : log (overlap u (γ₀+x)) ≤ 0 := by
    apply log_nonpos (overlap_pos hpos h1 _).le
    rw [← joint_eq_overlap hpos h1.le]; exact measureReal_le_one
  have k := tangent_bound (show 0<1-l by linarith) (by linarith)
    (show 0≤1-u by linarith) v y (γ := γ₀)
  have h : scoreTerm γ₀ u l x ≤ 0 := by
    unfold scoreTerm; nlinarith [mul_nonpos_of_nonneg_of_nonpos hl.le lp,sq_nonneg x]
  linarith

#print axioms reduced_box_bound
#print axioms certified_box_bound
#print axioms score_box
#print axioms tangent_bound
end FriendlyGaussian

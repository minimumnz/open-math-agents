import CheckedAssumption

/-! # The certified optima expressed in Gaussian probabilities -/

namespace FriendlyGaussian
open Real Set MeasureTheory Filter
open scoped Topology

noncomputable def probabilityTerm (γ b x : ℝ) := -2*x^2 +
  2*b*log (((halfVarianceNormal.prod halfVarianceNormal) (jointEvent b (γ+x))).toReal)

noncomputable def probabilityScore (γ b x y : ℝ) :=
  2*log 2 + 2*binEntropy b + probabilityTerm γ b x + probabilityTerm γ (1-b) y

theorem probability_score_eq {b : ℝ} (hb : b∈Icc (0:ℝ) 1) (γ x y : ℝ) :
    probabilityScore γ b x y = score γ b x y := by
  have term {a : ℝ} (lo : 0≤a) (hi : a≤1) (w : ℝ) : probabilityTerm γ a w=scoreTerm γ a a w := by
    rcases lo.eq_or_lt with rfl|pos
    · simp [probabilityTerm,scoreTerm]
    · simp [probabilityTerm,scoreTerm,joint_eq_overlap pos hi]
  rw [probabilityScore,score,term hb.1 hb.2,term (by linarith [hb.2]) (by linarith [hb.1])]

noncomputable def probabilityPeak (γ : ℝ) :=
  ⨆ x : ℝ, -x^2+log 2+log ((halfVarianceNormal (Ioi (γ+x))).toReal)

theorem probability_peak_eq (γ : ℝ) : probabilityPeak γ=firstPeak γ := by
  simp only [probabilityPeak,halfVarianceNormal,Q_probability,firstPeak,firstScore]

def probabilityScores (γ l u : ℝ) : Set ℝ :=
  {s | ∃ b∈Icc l u, ∃ x y, probabilityScore γ b x y=s}

theorem probability_scores_eq {l u : ℝ} (lo : 0≤l) (hi : u≤1) (γ : ℝ) :
    probabilityScores γ l u=scoreValues γ l u := by
  ext z
  constructor <;> rintro ⟨b,hb,x,y,eq⟩ <;> refine ⟨b,hb,x,y,?_⟩
  · rwa [←probability_score_eq ⟨lo.trans hb.1,hb.2.trans hi⟩]
  · rwa [probability_score_eq ⟨lo.trans hb.1,hb.2.trans hi⟩]

theorem probability_assumption_1_5 :
    ∃ c, probabilityPeak c=0 ∧ (∀ η, probabilityPeak η=0 → η=c) ∧
      ∀ γ∈Icc (c-10^(-25:ℤ)) (c+10^(-25:ℤ)), ∃ v : ℝ,
        (∀ w : ℝ, -w^2+log 2+log ((halfVarianceNormal (Ioi (γ+w))).toReal)=probabilityPeak γ ↔ w=v) ∧
        IsGreatest (probabilityScores γ 0 0.001) (2*probabilityPeak γ) ∧
        IsGreatest (probabilityScores γ 0.001 0.999) (4*probabilityPeak γ) ∧
        (∀ b∈Icc (0.001:ℝ) 0.999, ∀ x y, probabilityScore γ b x y=4*probabilityPeak γ ↔ b=1/2 ∧ x=v ∧ y=v) ∧
        ∀ db dx dy : ℝ, dx≠0 ∨ dy≠0 ∨ db≠0 →
          deriv^[2] (fun t => probabilityScore γ (1/2+t*db) (v+t*dx) (v+t*dy)) 0 < 0 := by
  obtain ⟨c,root,unique,win⟩ := checked_assumption_1_5
  simp only [probability_peak_eq]
  refine ⟨c,root,unique,?_⟩
  intro γ hγ
  obtain ⟨v,h⟩ := win γ hγ
  refine ⟨v,?_,?_,?_,?_,?_⟩
  · simpa only [firstScore,halfVarianceNormal,Q_probability] using h.firstOptimizer
  · rw [probability_scores_eq (by norm_num) (by norm_num)]; exact h.endpoint
  · rw [probability_scores_eq (by norm_num) (by norm_num)]; exact h.interior
  · intro b hb x y
    rw [probability_score_eq ⟨by linarith [hb.1],by linarith [hb.2]⟩]
    exact h.uniqueInterior b hb x y
  · intro db dx dy nz
    have near : ∀ᶠ t : ℝ in 𝓝 0, (1/2+t*db:ℝ)∈Ioo 0 1 := by
      have cont : ContinuousAt (fun t : ℝ => 1/2+t*db) 0 := by fun_prop
      exact cont (isOpen_Ioo.mem_nhds (by norm_num))
    have eq : (fun t => probabilityScore γ (1/2+t*db) (v+t*dx) (v+t*dy)) =ᶠ[𝓝 0]
        (fun t => score γ (1/2+t*db) (v+t*dx) (v+t*dy)) :=
      near.mono fun t ht => probability_score_eq ⟨ht.1.le,ht.2.le⟩ _ _ _
    change deriv (deriv _) 0 < 0
    rw [eq.deriv.deriv_eq]
    exact h.curvature db dx dy nz

#print axioms probability_assumption_1_5
end FriendlyGaussian

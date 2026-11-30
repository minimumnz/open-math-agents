import BSDConductorOrderBound
import BSDSharedTail

/-! A conductor-bounded search window for the real moments appearing in the
corrected R2 reduction. -/
namespace BSDRepairedTailWindow
open BSDConductorOrderBound WeierstrassCurve WeierstrassCurve.Affine Complex MeasureTheory Set
noncomputable section

def tail (P : WeakFEPair ℂ) (n : ℕ) :=
  ∫ t in Ioi (1:ℝ), Real.log t^n*(P.f t).re

private theorem derivative (P : WeakFEPair ℂ) (hP : IsStrongFEPair P) (hk : P.k=2) (hg : P.g=P.f)
    (hr : ∀ t : ℝ, 0<t → (P.f t).im=0) (n : ℕ) (hε : (-1:ℂ)^n=P.ε) :
    iteratedDeriv n P.Λ 1 = ((2*tail P n:ℝ):ℂ) := by
  have hp : P.ε*(-1:ℂ)^n=1 := by rw [←hε,←pow_add,←two_mul,pow_mul]; norm_num
  rw [BSDSharedTail.central_derivative_eq_tail_logMoment hP hk hg,hp]
  push_cast
  unfold tail
  rw [← integral_complex_ofReal]
  have hz (t : ℝ) (ht : t∈Ioi (1:ℝ)) : P.f t=((P.f t).re:ℂ) := by
    exact Complex.ext rfl (by simpa using hr t (lt_trans zero_lt_one ht))
  have he : (∫ t in Ioi (1:ℝ), Real.log t^n • P.f t)=
      ∫ t in Ioi (1:ℝ), ((Real.log t^n*(P.f t).re:ℝ):ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change Real.log t^n • P.f t = ((Real.log t^n*(P.f t).re:ℝ):ℂ)
    conv_lhs => rw [hz t ht]
    simp [Complex.real_smul]
  rw [he]; ring

/-- Every corrected model has a first nonzero parity-compatible real moment
within the explicit conductor bound. It gives the order of every continuation. -/
theorem first_tail {E : Affine ℚ} {C : ℕ} {P : WeakFEPair ℂ} (hc : 0<C) (hP : IsStrongFEPair P)
    (hk : P.k=2) (hg : P.g=P.f) (h : Matches E C P) (hr : ∀ t : ℝ, 0<t → (P.f t).im=0) :
    ∃ k : ℕ, k≤2+2*Nat.clog 2 C ∧ 2^k<6*C^2 ∧ (-1:ℂ)^k=P.ε ∧ tail P k≠0 ∧
      (∀ j < k, (-1:ℂ)^j=P.ε → tail P j=0) ∧
      ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1=k := by
  obtain ⟨k,ha,hb⟩ := completed_multiplicity hc hP hk hg h
  obtain ⟨F,hF,hord⟩ := normalized_continuation hc hP h
  rw [(hP.differentiable_Λ.analyticAt 1).meromorphicOrderAt_eq,ha] at hord
  have ho : meromorphicOrderAt F 1=k := by simpa using hord
  obtain ⟨i,hi,_,hB⟩ := conductor_bound hc hP hk hg h F hF
  have e : i=k := by exact_mod_cast hi.symm.trans ho
  obtain ⟨hLow,hTop⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hP.differentiable_Λ.analyticAt 1)).mp ha
  have hε := BSDSharedTail.root_number_eq_sign_of_nonzero_central_derivative
    (BSDStrongStripBound.reflection P hP hk hg) hTop
  refine ⟨k,e ▸ hB,hb,hε,?_,?_,fun L hL ↦ (meromorphicOrderAt_congr (hL.unique hF 1)).trans ho⟩
  · intro hz; rw [derivative P hP hk hg hr k hε,hz] at hTop; simp at hTop
  · intro j hj hε'
    have H := hLow j hj
    rw [derivative P hP hk hg hr j hε'] at H
    have := Complex.ofReal_eq_zero.mp H; linarith

theorem weakBSD_iff {E : Affine ℚ} {C : ℕ} {P : WeakFEPair ℂ} (hc : 0<C) (hP : IsStrongFEPair P)
    (hk : P.k=2) (hg : P.g=P.f) (h : Matches E C P) (hr : ∀ t : ℝ, 0<t → (P.f t).im=0) :
    NumberField.WeakBSD E ↔
      let r := Module.finrank ℤ E.Point
      r≤2+2*Nat.clog 2 C ∧ (-1:ℂ)^r=P.ε ∧ tail P r≠0 ∧
        ∀ j < r, (-1:ℂ)^j=P.ε → tail P j=0 := by
  obtain ⟨k,hB,_,he,hn,hl,ho⟩ := first_tail hc hP hk hg h hr
  constructor
  · rintro ⟨L,hL,hs⟩
    have eqRank : k=Module.finrank ℤ E.Point := by exact_mod_cast (ho L hL).symm.trans hs
    simpa only [←eqRank] using And.intro hB (And.intro he (And.intro hn hl))
  · rintro ⟨_,heR,hnR,hlR⟩
    obtain ⟨L,hL,_⟩ := normalized_continuation hc hP h
    refine ⟨L,hL,?_⟩
    have eqRank : k=Module.finrank ℤ E.Point := by
      rcases lt_trichotomy k (Module.finrank ℤ E.Point) with hlt|eq|hgt
      · exact (hn (hlR k hlt he)).elim
      · exact eq
      · exact (hnR (hl _ hgt heR)).elim
    rw [←eqRank]; exact ho L hL

/-- The repaired H4 has a one-term witness whenever the arithmetic window
contains the entire conductor window and has the prescribed root number. -/
theorem upper_witness {E : Affine ℚ} {C : ℕ} {P : WeakFEPair ℂ} (hc : 0<C) (hP : IsStrongFEPair P)
    (hk : P.k=2) (hg : P.g=P.f) (h : Matches E C P) (hr : ∀ t : ℝ, 0<t → (P.f t).im=0)
    (hε : P.ε=(-1:ℂ)^(Module.finrank ℤ E.Point))
    (hw : 2+2*Nat.clog 2 C ≤ Module.finrank ℤ E.Point+1) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (c : Fin m → ℝ),
      (∀ i, n i≤Module.finrank ℤ E.Point+1) ∧
      (∀ i, (-1:ℂ)^(n i)=(-1:ℂ)^(Module.finrank ℤ E.Point)) ∧
      (∫ t in Ioi (1:ℝ), ∑ i, c i*(Real.log t^(n i)*(P.f t).re))≠0 := by
  obtain ⟨k,hk',_,he,hn,_⟩ := first_tail hc hP hk hg h hr
  refine ⟨1,fun _ ↦ k,fun _ ↦ 1,fun _ ↦ hk'.trans hw,fun _ ↦ he.trans hε,?_⟩
  simpa [tail] using hn

end
end BSDRepairedTailWindow

import BSDTwoIsogenyMap
import BSDCentralCertificate

/-! Marking any rational point of order two gives an explicit partner with
the same weak BSD status. Applications to the congruent-number curves. -/

open WeierstrassCurve WeierstrassCurve.Affine BSDTwoIsogenyMap BSDGoodTraces

namespace BSDMarkedPartners

private lemma discr (a b : ℚ) : (M a b).Δ=16*b^2*(a^2-4*b) := by
  simp [markedEq,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]; ring

theorem dual_elliptic (a b : ℚ) [(M a b).IsElliptic] : (Dual a b).IsElliptic := by
  have h := ((M a b).isElliptic_iff.mp (inferInstance : (M a b).IsElliptic)).ne_zero
  rw [discr] at h
  rw [WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero,discr]
  have hb : b≠0 := by intro he; exact h (by simp [he])
  have hc : a^2-4*b≠0 := by intro he; exact h (by rw [he,mul_zero])
  rw [show (-2*a)^2-4*(a^2-4*b)=16*b by ring]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)) (mul_ne_zero (by norm_num) hb)

/-- Move the given point to (0,0) and complete the square in y. -/
def atPoint (E : WeierstrassCurve.Affine ℚ) (x y : ℚ) : VariableChange ℚ :=
  ⟨1,x,-E.a₁/2,y⟩

theorem marked_of_point (E : WeierstrassCurve.Affine ℚ) (x y : ℚ)
    (he : E.Equation x y) (h2 : y=E.negY x y) :
    let W := atPoint E x y • E
    W=M W.a₂ W.a₄ := by
  intro W
  have hh := he
  rw [Affine.equation_iff] at hh
  have hy : 2*y+E.a₁*x+E.a₃=0 := by simp only [Affine.negY] at h2; linarith
  ext
  · simp [W,atPoint,markedEq,variableChange_a₁]; ring
  · rfl
  · simp [W,atPoint,markedEq,variableChange_a₃]; linarith
  · rfl
  · simp [W,atPoint,markedEq,variableChange_a₆]; linear_combination -hh

/-- No assumption on a rational Weierstrass model beyond ellipticity and a
self-negative affine point is required. -/
theorem weakBSD_at_point (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (x y : ℚ)
    (he : E.Equation x y) (h2 : y=E.negY x y) :
    let W := atPoint E x y • E
    NumberField.WeakBSD E ↔ NumberField.WeakBSD (Dual W.a₂ W.a₄) := by
  intro W
  have hw := marked_of_point E x y he h2
  change W=M W.a₂ W.a₄ at hw
  have : (M W.a₂ W.a₄).IsElliptic := hw ▸ (inferInstance : W.IsElliptic)
  have := dual_elliptic W.a₂ W.a₄
  exact ((BSDModelInvariance.weakBSD_change E (atPoint E x y)).symm.trans (iff_of_eq (congrArg NumberField.WeakBSD hw))).trans (weakBSD_two_isogeny W.a₂ W.a₄)

/-- The hypothesis can also be supplied in the rational Mordell–Weil group. -/
theorem weakBSD_at_two_torsion (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (P : E.Point) (hp : P≠0) (h2 : 2 • P=0) :
    ∃ x y : ℚ, ∃ he : E.Equation x y, P=Point.mk he ∧
      let W := atPoint E x y • E
      NumberField.WeakBSD E ↔ NumberField.WeakBSD (Dual W.a₂ W.a₄) := by
  cases P with
  | zero => exact False.elim (hp rfl)
  | some x y h =>
    have hneg : Point.some x y h = -Point.some x y h := eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using h2)
    rw [Point.neg_some,Point.some.injEq] at hneg
    exact ⟨x,y,h.1,rfl,weakBSD_at_point E x y h.1 hneg.2⟩

open BSDRankSampling

/-- All three nontrivial rational two-torsion kernels on C_N. -/
theorem congruent_partners (N : ℕ) [NeZero N] :
    NumberField.WeakBSD (congruentCurve N) ↔
    (NumberField.WeakBSD (M 0 (4*(N:ℚ)^2)) ∧
     NumberField.WeakBSD (M (-6*(N:ℚ)) ((N:ℚ)^2)) ∧
     NumberField.WeakBSD (M (6*(N:ℚ)) ((N:ℚ)^2))) := by
  have H (r : ℚ) (hr : r^3=(N:ℚ)^2*r) :
      NumberField.WeakBSD (congruentCurve N) ↔ NumberField.WeakBSD (M (-6*r) (4*(N:ℚ)^2-3*r^2)) := by
    have he : (congruentCurve N).Equation r 0 := by
      simp [Affine.equation_iff,congruentCurve]; linarith
    have h := weakBSD_at_point (congruentCurve N) r 0 he (by simp [Affine.negY,congruentCurve])
    convert h using 2
    ext <;> simp [atPoint,congruentCurve,markedEq,variableChange_a₂,variableChange_a₄] <;> ring
  have h0 := H 0 (by ring)
  have h1 := H N (by ring)
  have h₂ := H (-N) (by ring)
  simp at h0
  rw [show 4*(N:ℚ)^2-3*(N:ℚ)^2=(N:ℚ)^2 by ring] at h1
  rw [show 4*(N:ℚ)^2-3*(-(N:ℚ))^2=(N:ℚ)^2 by ring,
    show -6*(-(N:ℚ))=6*(N:ℚ) by ring] at h₂
  exact ⟨fun h ↦ ⟨h0.mp h,h1.mp h,h₂.mp h⟩,fun h ↦ h0.mpr h.1⟩

/-- Three explicit partners for each of the ten formally checked parameters. -/
theorem thirty_partners (N : ℕ) (hm : N ∈ ({3,5,6,7,11,19,43,59,67,83}:Finset ℕ)) :
    NumberField.WeakBSD (M 0 (4*(N:ℚ)^2)) ∧
    NumberField.WeakBSD (M (-6*(N:ℚ)) ((N:ℚ)^2)) ∧
    NumberField.WeakBSD (M (6*(N:ℚ)) ((N:ℚ)^2)) := by
  have hpos : N≠0 := by
    intro he; subst N; exact (by decide : 0 ∉ ({3,5,6,7,11,19,43,59,67,83}:Finset ℕ)) hm
  have : NeZero N := ⟨hpos⟩
  apply (congruent_partners N).mp
  by_cases hs : N ∈ ({3,5,6,7}:Finset ℕ)
  · exact BSDCongruentDescent.weakBSD_small_congruent_curves N hs
  have H : ∀ m ∈ ({3,5,6,7,11,19,43,59,67,83}:Finset ℕ), m ∉ ({3,5,6,7}:Finset ℕ) →
      m.Prime ∧ m%8=3 ∧ m≤100 := by decide +kernel
  obtain ⟨hp,hr,h100⟩ := H N hm hs
  exact BSDCentralCertificate.weakBSD_prime_three_le_100 hp hr h100

end BSDMarkedPartners

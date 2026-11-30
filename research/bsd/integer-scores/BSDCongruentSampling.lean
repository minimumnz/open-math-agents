import BSDEulerSampling
import BSDCongruentContinuation

/-! Comparing the integer scores directly with two-descent on rational points. -/

namespace BSDRankSampling

open Filter
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1

/-- The score comparison uses the actual number of rational cosets modulo doubling
and the size of the rational two-torsion. -/
def descentWindow (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (m : ℕ) : Prop :=
  let D : ℤ := (nsmulAddMonoidHom (α := E.Point) 2).range.index
  let T : ℤ := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
  4 * |T * score E.LFunction m 2 - D * score E.LFunction m 1| <
    D * |score E.LFunction m 1|

theorem weakBSD_iff_descent_scores (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    {L : ℂ → ℂ} (hL : HasseWeil.HasAnalyticContinuation E L) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔ ∃ᶠ m in atTop, descentWindow E m := by
  let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
  let D := (nsmulAddMonoidHom (α := E.Point) 2).range.index
  let : AddGroup.FG E.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  let : Module.Finite ℤ E.Point := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have hD : D = 2^Module.finrank ℤ E.Point * T :=
    AddSubgroup.index_range_nsmul_of_fg E.Point (by decide)
  have hDpos : 0 < D := by
    dsimp [D]
    rw [index_range_nsmul_eq]
    exact Nat.mul_pos (Nat.pos_of_ne_zero (relIndex_torsion_bound _).1) (by positivity)
  have hT : (0:ℤ) < T := by
    exact_mod_cast (Nat.pos_of_ne_zero (fun h ↦ by simp [hD,h] at hDpos))
  have hDz : (D:ℤ) = (2:ℤ)^Module.finrank ℤ E.Point * T := by exact_mod_cast hD
  rw [weakBSD_iff_integer_scores E hL]
  apply Filter.frequently_congr
  filter_upwards with m
  change _ ↔ 4 * |(T:ℤ) * _ - (D:ℤ) * _| < (D:ℤ) * |score E.LFunction m 1|
  rw [hDz, show (T:ℤ) * score E.LFunction m 2 -
      (2:ℤ)^Module.finrank ℤ E.Point * T * score E.LFunction m 1 =
      T * (score E.LFunction m 2 - score E.LFunction m 1 * 2^Module.finrank ℤ E.Point) by ring,
    abs_mul, abs_of_pos hT]
  rw [show (2:ℤ)^Module.finrank ℤ E.Point * T * |score E.LFunction m 1| =
    T * (|score E.LFunction m 1| * 2^Module.finrank ℤ E.Point) by ring,
    mul_left_comm (4:ℤ) T, mul_lt_mul_iff_right₀ hT]

/-- The congruent number curve y² = x³ − N²x. -/
def congruentCurve (N : ℕ) : WeierstrassCurve.Affine ℚ :=
  ⟨0,0,0, ((-((N:ℤ)^2):ℤ):ℚ), 0⟩

instance (N : ℕ) [NeZero N] : (congruentCurve N).IsElliptic :=
  OMATW.tw4A2_isElliptic _ (neg_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast NeZero.ne N)))

/-- For every squarefree congruent number curve the criterion has no continuation hypothesis. -/
theorem congruent_weakBSD_iff_descent_scores (N : ℕ) (hN : Squarefree N) :
    letI : NeZero N := ⟨hN.ne_zero⟩
    WeierstrassCurve.Affine.NumberField.WeakBSD (congruentCurve N) ↔
      ∃ᶠ m in atTop, descentWindow (congruentCurve N) m := by
  let : NeZero N := ⟨hN.ne_zero⟩
  obtain ⟨L, _, hd, hm, _⟩ := OMATW.hasseWeil_congruentNumberCurve N hN
  exact weakBSD_iff_descent_scores _ (L := L) ⟨hd.analyticAt, hm.2⟩

private theorem twist_elliptic (D n : ℤ)
    (hD : D ∈ ({1,-1,2,-2,4,-4,8,-8}:Finset ℤ)) (hn : Squarefree n) :
    (OMATW.ETw D n).IsElliptic := by
  have hd : D ≠ 0 := fun he ↦ by subst D; norm_num at hD
  exact OMATW.tw4A2_isElliptic _ (neg_ne_zero.mpr (mul_ne_zero hd (pow_ne_zero _ hn.ne_zero)))

/-- The same equivalence for all odd squarefree twists of the eight base models. -/
theorem twist_weakBSD_iff_descent_scores (D n : ℤ)
    (hD : D ∈ ({1,-1,2,-2,4,-4,8,-8}:Finset ℤ)) (hn : Squarefree n) (ho : Odd n) :
    letI := twist_elliptic D n hD hn
    WeierstrassCurve.Affine.NumberField.WeakBSD (OMATW.ETw D n) ↔
      ∃ᶠ m in atTop, descentWindow (OMATW.ETw D n) m := by
  let := twist_elliptic D n hD hn
  obtain ⟨L, _, hd, hm, _⟩ := OMATW.hasseWeil_ETw D hD n hn ho
  exact weakBSD_iff_descent_scores _ (L := L) ⟨hd.analyticAt, hm.2⟩

/-- The actual inequalities recur for all eight untwisted models, using their proven weak BSD. -/
theorem eight_base_curves_descent_scores (D : ℤ)
    (hD : D ∈ ({1,-1,2,-2,4,-4,8,-8}:Finset ℤ)) :
    letI := twist_elliptic D 1 hD squarefree_one
    ∃ᶠ m in atTop, descentWindow (OMATW.ETw D 1) m := by
  apply (twist_weakBSD_iff_descent_scores D 1 hD squarefree_one odd_one).mp
  simpa [OMATW.ETw] using OMAJ1728.weakBSD D hD

end BSDRankSampling

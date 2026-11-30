import ExceptionalRepair

/-! # The quarter-power exceptional set in the Green 91 switching reduction -/

namespace FriendlyGraph
open Green91 Real Finset
open scoped Classical symmDiff

/-- At the numerical scales in the upstream reduction the margin on ordinary
vertices covers the worst possible loss from switching the entire exceptional set. -/
theorem fourth_root_slack {m r : ℕ} (hm : 1048576 ≤ m)
    (hr : (r:ℝ) ≤ (m:ℝ) ^ (1/4:ℝ)) :
    2+2*(r:ℝ) ≤ (1/10:ℝ)*√(2*m) := by
  have nonneg : 0≤(m:ℝ) := Nat.cast_nonneg _
  let q := √(√(m:ℝ))
  have eq : q = (m:ℝ)^(1/4:ℝ) := by
    unfold q; rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul nonneg]; norm_num
  have s : (1024:ℝ) ≤ √(m:ℝ) := (le_sqrt (by norm_num) nonneg).mpr (by norm_num; exact hm)
  have q32 : 32 ≤ q := (le_sqrt (by norm_num) (sqrt_nonneg _)).mpr (by norm_num; exact s)
  have qsq : q^2 = √(m:ℝ) := sq_sqrt (sqrt_nonneg _)
  have dom := sqrt_le_sqrt (show (m:ℝ) ≤ 2*m by linarith)
  rw [← eq] at hr
  nlinarith [mul_nonneg (show 0≤q-32 by linarith) (show 0≤q by linarith)]

theorem exceptional_set_criterion {m : ℕ} (hm : 1048576≤ m)
    {G : SimpleGraph (Fin (2*m))} (s E : Finset (Fin (2*m)))
    (small : (E.card:ℝ)≤(m:ℝ)^(1/4:ℝ))
    (ordinary : ∀ v∉E, (1/10:ℝ)*√(2*m) ≤ (friendliness G s v : ℝ)) :
    (∃ U : Finset (Fin (2*m)), U.card≤E.card ∧ (s ∆ U).card=s.card ∧ ∀ v, 2≤friendliness G (s ∆ U) v) ↔
    ∃ U : Finset (Fin (2*m)), U⊆E ∧ (s ∆ U).card=s.card ∧ ∀ v∈E, 2≤friendliness G (s ∆ U) v := by
  have slack := fourth_root_slack hm small
  have gap (v : Fin (2*m)) (hv : v∉E) : 2+2*(E.card:ℤ)≤friendliness G s v := by
    exact_mod_cast slack.trans (ordinary v hv)
  rw [local_repair_iff s E (by norm_num : (0:ℤ)<2) gap]
  constructor
  · rintro ⟨U,le,_,card,check⟩; exact ⟨U,le,card,check⟩
  · rintro ⟨U,le,card,check⟩; exact ⟨U,le,card_le_card le,card,check⟩

#print axioms exceptional_set_criterion
end FriendlyGraph

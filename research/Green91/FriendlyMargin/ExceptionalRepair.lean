import GraphSwitch

/-! # Certifying and excluding local repairs of nearly friendly bisections -/

namespace FriendlyGraph
open Green91 Finset
open scoped Classical symmDiff

theorem degreeInto_le_card {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (v : Fin n) :
    degreeInto G U v ≤ U.card := by
  classical
  apply card_le_card
  exact fun w hw => (mem_filter.mp hw).2.2

/-- If all vertices outside E start with margin at least h+2r, switching r
vertices of E cannot spoil any of the vertices outside E. -/
theorem check_only_exceptional {n : ℕ} {G : SimpleGraph (Fin n)} {s U E : Finset (Fin n)}
    {h : ℤ} {r : ℕ} (subset : U⊆E) (budget : U.card ≤ r)
    (good : ∀ v∉E, h+2*(r:ℤ) ≤ friendliness G s v) :
    (∀ v, h ≤ friendliness G (s ∆ U) v) ↔ ∀ v∈E, h ≤ friendliness G (s ∆ U) v := by
  refine ⟨fun all v _ => all v,fun localCheck v => ?_⟩
  by_cases exc : v∈E
  · exact localCheck v exc
  · have stable := (abs_le.mp (switch_error G s U v)).1
    rw [if_neg (fun hv => exc (subset hv))] at stable
    have deg : (degreeInto G U v : ℤ)≤r := by exact_mod_cast (degreeInto_le_card G U v).trans budget
    linarith [good v exc]

/-- Conversely, a switch with budget r that leaves every final margin at least
h cannot move an original vertex whose margin is already greater than 2r-h. -/
theorem moved_margin_ceiling {n : ℕ} {G : SimpleGraph (Fin n)} {s U : Finset (Fin n)}
    {h : ℤ} {r : ℕ} (budget : U.card ≤ r) (repaired : ∀ v, h ≤ friendliness G (s ∆ U) v)
    {v : Fin n} (hv : v∈U) : friendliness G s v ≤ 2*(r:ℤ)-h := by
  have stable := (abs_le.mp (switch_error G s U v)).2
  rw [if_pos hv] at stable
  have deg : (degreeInto G U v : ℤ)≤r := by exact_mod_cast (degreeInto_le_card G U v).trans budget
  linarith [repaired v]

/-- For positive target margin, every successful switch of at most r vertices
lies in E. To find all such partitions, only subsets of E and the margins in E
need to be tested. -/
theorem local_repair_iff {n : ℕ} {G : SimpleGraph (Fin n)} (s E : Finset (Fin n))
    {h : ℤ} {r : ℕ} (pos : 0<h) (good : ∀ v∉E, h+2*(r:ℤ) ≤ friendliness G s v) :
    (∃ U : Finset (Fin n), U.card≤r ∧ (s ∆ U).card=s.card ∧ ∀ v, h≤friendliness G (s ∆ U) v) ↔
    ∃ U : Finset (Fin n), U⊆E ∧ U.card≤r ∧ (s ∆ U).card=s.card ∧ ∀ v∈E, h≤friendliness G (s ∆ U) v := by
  constructor
  · rintro ⟨U,small,card,works⟩
    refine ⟨U,?_,small,card,fun v _ => works v⟩
    intro v hv
    by_contra outside
    have bound := moved_margin_ceiling small works hv
    linarith [good v outside]
  · rintro ⟨U,subset,small,card,works⟩
    exact ⟨U,small,card,(check_only_exceptional subset small good).2 works⟩

#print axioms local_repair_iff
end FriendlyGraph

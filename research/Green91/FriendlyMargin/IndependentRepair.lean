import ExceptionalRepair

/-! # Unique candidate switch on an independent exceptional set -/

namespace FriendlyGraph
open Green91 Finset
open scoped Classical symmDiff

private theorem independent_switch {n : ℕ} {G : SimpleGraph (Fin n)} {s U E : Finset (Fin n)}
    (indep : G.IsIndepSet (E : Set (Fin n))) (sub : U⊆E) {v : Fin n} (hv : v∈E) :
    friendliness G (s ∆ U) v = if v∈U then -friendliness G s v else friendliness G s v := by
  have zero : degreeInto G U v = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨adj,mem⟩ := (mem_filter.mp hw).2
    exact indep hv (sub mem) adj.ne adj
  have err := switch_error G s U v
  rw [zero] at err
  apply sub_eq_zero.mp; simpa using err

noncomputable def negativeVertices {n : ℕ} (G : SimpleGraph (Fin n)) (s E : Finset (Fin n)) :=
  E.filter fun v => friendliness G s v < 0

/-- For an independent exceptional set, a repair with positive margin must
switch exactly the negative vertices. Hence one balance check and the absolute
original margins decide whether a switch supported on E works. -/
theorem independent_repair_iff {n : ℕ} {G : SimpleGraph (Fin n)} (s E : Finset (Fin n))
    {h : ℤ} (pos : 0<h) (indep : G.IsIndepSet (E : Set (Fin n))) :
    (∃ U : Finset (Fin n), U⊆E ∧ (s ∆ U).card=s.card ∧ ∀ v∈E, h≤friendliness G (s ∆ U) v) ↔
    (s ∆ negativeVertices G s E).card=s.card ∧ ∀ v∈E, h≤|friendliness G s v| := by
  constructor
  · rintro ⟨U,sub,balanced,works⟩
    have localMargin (v : Fin n) (hv : v∈E) := works v hv
    have unique : U = negativeVertices G s E := by
      ext v
      simp only [negativeVertices,mem_filter]
      by_cases inE : v∈E
      · have e := localMargin v inE
        rw [independent_switch indep sub inE] at e
        by_cases inU : v∈U
        · rw [if_pos inU] at e
          exact ⟨fun _ => ⟨inE,by omega⟩,fun _ => inU⟩
        · rw [if_neg inU] at e
          exact ⟨fun hv => (inU hv).elim,fun hv => by omega⟩
      · exact ⟨fun hv => (inE (sub hv)).elim,fun hv => (inE hv.1).elim⟩
    refine ⟨unique ▸ balanced,fun v hv => ?_⟩
    have e := works v hv
    rw [independent_switch indep sub hv] at e
    split_ifs at e
    · exact e.trans (neg_le_abs _)
    · exact e.trans (le_abs_self _)
  · rintro ⟨balanced,margin⟩
    let N := negativeVertices G s E
    have sub : N⊆E := filter_subset _ _
    refine ⟨N,sub,balanced,fun v hv => ?_⟩
    rw [independent_switch indep sub hv]
    by_cases neg : friendliness G s v < 0
    · have mem : v∈N := mem_filter.mpr ⟨hv,neg⟩
      simpa only [if_pos mem,abs_of_neg neg] using margin v hv
    · have mem : v∉N := fun m => neg (mem_filter.mp m).2
      simpa only [if_neg mem,abs_of_nonneg (le_of_not_gt neg)] using margin v hv

#print axioms independent_repair_iff
end FriendlyGraph

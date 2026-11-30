import FormalConjectures.GreensOpenProblems.«91»

/-! # From a positive friendly margin to the strict Green 91 event -/

namespace FriendlyGraph
open Green91 Filter MeasureTheory
open scoped Topology
open scoped Classical

/-- Number of neighbors in a given side of the partition. -/
noncomputable def degreeInto {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun w => G.Adj v w ∧ w∈s).card

/-- Definition 1.1 in Minzer, Sah and Sawhney, with the second side represented by the complement. -/
def hasEquipartition {n : ℕ} (G : SimpleGraph (Fin n)) (H : ℝ) : Prop :=
  ∃ s : Finset (Fin n), s.card ≤ sᶜ.card+1 ∧ sᶜ.card ≤ s.card+1 ∧
    (∀ v∈s, H + degreeInto G sᶜ v ≤ degreeInto G s v) ∧
    (∀ v∈sᶜ, H + degreeInto G s v ≤ degreeInto G sᶜ v)

theorem friendliness_compl {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v : Fin n) :
    friendliness G sᶜ v = friendliness G s v := by
  classical
  by_cases hv : v∈s <;> simp [friendliness,hv]

theorem friendliness_side {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v : Fin n) :
    friendliness G s v = if v∈s then (degreeInto G s v : ℤ)-degreeInto G sᶜ v
      else (degreeInto G sᶜ v : ℤ)-degreeInto G s v := by
  classical
  by_cases h : v∈s <;> simp [friendliness,degreeInto,h]

theorem equipartition_iff {n : ℕ} (G : SimpleGraph (Fin n)) (H : ℝ) :
    hasEquipartition G H ↔ ∃ s : Finset (Fin n), s.card = n/2 ∧ ∀ v, H ≤ (friendliness G s v : ℝ) := by
  classical
  constructor
  · rintro ⟨s,a,b,hs,hc⟩
    have f (v : Fin n) : H ≤ (friendliness G s v : ℝ) := by
      rw [friendliness_side]
      by_cases hv : v∈s
      · rw [if_pos hv]; push_cast; linarith [hs v hv]
      · rw [if_neg hv]; push_cast; linarith [hc v (Finset.mem_compl.mpr hv)]
    have eqn := Finset.card_add_card_compl s
    rw [Fintype.card_fin] at eqn
    by_cases small : s.card ≤ sᶜ.card
    · exact ⟨s,by omega,f⟩
    · exact ⟨sᶜ,by omega,fun v => by simpa only [friendliness_compl] using f v⟩
  · rintro ⟨s,h,f⟩
    have eqn := Finset.card_add_card_compl s
    rw [Fintype.card_fin] at eqn
    refine ⟨s,by omega,by omega,?_,?_⟩
    · intro v hv
      have e := f v
      rw [friendliness_side,if_pos hv] at e
      push_cast at e; linarith
    · intro v hv
      have e := f v
      rw [friendliness_side,if_neg (Finset.mem_compl.mp hv)] at e
      push_cast at e; linarith

/-- A positive square-root margin with high probability implies the exact all-orders
probability limit in Green's problem 91, including odd numbers of vertices. -/
theorem all_friendly_of_margin {c : ℝ} (hc : 0<c)
    (lower : Tendsto (fun n : ℕ => prob n (fun G => hasEquipartition G (c*Real.sqrt n))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => prob n fun G =>
      ∃ s : Finset (Fin n), s.card=n/2 ∧ ∀ v, 0<friendliness G s v) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower (tendsto_const_nhds (x := (1:ENNReal)))
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    apply measure_mono
    intro G h
    obtain ⟨s,hs,margin⟩ := (equipartition_iff G _).mp h
    refine ⟨s,hs,fun v => ?_⟩
    have pos := (mul_pos hc (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).trans_le (margin v)
    exact_mod_cast pos
  · exact Filter.Eventually.of_forall fun n => by unfold prob; exact prob_le_one

#print axioms equipartition_iff
#print axioms all_friendly_of_margin
end FriendlyGraph

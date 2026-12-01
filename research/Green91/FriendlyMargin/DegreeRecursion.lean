import DegreeTail

/-! Exact vertex-deletion recursion for simultaneous degree thresholds. -/

namespace FriendlyGraph
open Finset
open scoped Classical

noncomputable def degreeThresholdCount {n : ℕ} (h : Fin n → ℤ) : ℕ :=
  ∑ G : SimpleGraph (Fin n), if ∀ v, h v ≤ (degreeInto G univ v : ℤ) then 1 else 0

theorem old_degree {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    degreeInto (extendGraph G S) univ v.castSucc = degreeInto G univ v + (if v ∈ S then 1 else 0) := by
  classical
  simp only [degreeInto, card_filter, Fin.sum_univ_castSucc, mem_univ, and_true]
  simp [extendGraph, extendRel]

theorem degreeThresholdCount_succ {n : ℕ} (h : Fin (n+1) → ℤ) :
    degreeThresholdCount h = ∑ S : Finset (Fin n), if h (Fin.last n) ≤ (S.card : ℤ) then
      degreeThresholdCount (fun v => h v.castSucc - if v ∈ S then 1 else 0) else 0 := by
  classical
  unfold degreeThresholdCount
  rw [←(splitGraph n).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro S _
  have last (G : SimpleGraph (Fin n)) :
      degreeInto (extendGraph G S) univ (Fin.last n) = S.card := by
    rw [degree_last]
    exact congrArg (fun p : SimpleGraph (Fin n) × Finset (Fin n) => p.2.card)
      ((splitGraph n).apply_symm_apply (G,S))
  by_cases good : h (Fin.last n) ≤ (S.card : ℤ)
  · rw [if_pos good]
    apply sum_congr rfl
    intro G _
    change (if ∀ v, h v ≤ (degreeInto (extendGraph G S) univ v : ℤ) then _ else _) = _
    congr 1
    apply propext
    constructor
    · intro all v
      dsimp only
      have hv := all v.castSucc
      rw [old_degree, Nat.cast_add] at hv
      split_ifs at * <;> omega
    · intro all v
      induction v using Fin.lastCases with
      | last => simpa [last] using good
      | cast i =>
        rw [old_degree, Nat.cast_add]
        specialize all i
        dsimp only at all
        split_ifs at * <;> omega
  · rw [if_neg good]
    apply sum_eq_zero
    intro G _
    apply if_neg
    intro all
    have hv := all (Fin.last n)
    change h _ ≤ (degreeInto (extendGraph G S) univ (Fin.last n) : ℤ) at hv
    exact good (by simpa [last] using hv)

theorem degreeThresholdCount_zero (h : Fin 0 → ℤ) : degreeThresholdCount h = 1 := by
  classical
  simp [degreeThresholdCount]

#print axioms degreeThresholdCount_succ

theorem degreeThresholdCount_eq_card {n : ℕ} (h : Fin n → ℤ) :
    degreeThresholdCount h =
    ({G : SimpleGraph (Fin n) | ∀ v, h v ≤ (degreeInto G univ v : ℤ)} : Set _).ncard := by
  classical
  rw [←Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  rfl

theorem first_moment_degree_count {k : ℕ} (s : Finset (Fin (2*k))) (cs : s.card=k) (j : ℤ) :
    momentOne k j = (k.centralBinom : ℝ) *
      ((degreeThresholdCount (n := 2*k) (fun _ => (k:ℤ)+j) : ℝ) * (2:ℝ)⁻¹^((2*k).choose 2)) := by
  rw [first_moment_degrees _ s cs, graphMass_count, degreeThresholdCount_eq_card]
  congr 3
  have events : minimumDegreeEvent (n := 2*k) ((k:ℝ)+j) =
      {G : SimpleGraph (Fin (2*k)) | ∀ v, (k:ℤ)+j ≤ (degreeInto G univ v : ℤ)} := by
    ext G
    change (∀ v, (k:ℝ)+j ≤ _) ↔ ∀ v, (k:ℤ)+j ≤ _
    constructor <;> intro all v <;> exact_mod_cast all v
  rw [events]

#print axioms first_moment_degree_count
end FriendlyGraph

import DegreeRecursion
import OverlapMoment

/-! Simultaneous degree counts for a graph and its Seidel switch. -/

namespace FriendlyGraph
open Finset
open scoped Classical symmDiff

def oldSide {n : ℕ} (c : Finset (Fin (n+1))) :=
  univ.filter fun v : Fin n => v.castSucc ∈ c

def switchedNeighbors {n : ℕ} (c : Finset (Fin (n+1))) (S : Finset (Fin n)) :=
  univ.filter fun v : Fin n =>
    if (v.castSucc∈c ↔ Fin.last n∈c) then v∈S else v∉S

theorem switch_extension {n : ℕ} (c : Finset (Fin (n+1))) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    seidel c (extendGraph G S) = extendGraph (seidel (oldSide c) G) (switchedNeighbors c S) := by
  classical
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [seidel, extendGraph, extendRel, switchedNeighbors, oldSide, iff_comm]

noncomputable def pairedDegreeCount {n : ℕ} (c : Finset (Fin n)) (h t : Fin n → ℤ) : ℕ :=
  ∑ G : SimpleGraph (Fin n), if ∀ v, h v ≤ (degreeInto G univ v : ℤ) ∧
    t v ≤ (degreeInto (seidel c G) univ v : ℤ) then 1 else 0

theorem pairedDegreeCount_succ {n : ℕ} (c : Finset (Fin (n+1))) (h t : Fin (n+1) → ℤ) :
    pairedDegreeCount c h t = ∑ S : Finset (Fin n),
      let T := switchedNeighbors c S
      if h (Fin.last n) ≤ (S.card : ℤ) ∧ t (Fin.last n) ≤ (T.card : ℤ) then
        pairedDegreeCount (oldSide c) (fun v => h v.castSucc - if v∈S then 1 else 0)
          (fun v => t v.castSucc - if v∈T then 1 else 0) else 0 := by
  classical
  unfold pairedDegreeCount
  rw [←(splitGraph n).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro S _
  let T := switchedNeighbors c S
  have last (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
      degreeInto (extendGraph G A) univ (Fin.last n) = A.card := by
    rw [degree_last]
    exact congrArg (fun p : SimpleGraph (Fin n) × Finset (Fin n) => p.2.card)
      ((splitGraph n).apply_symm_apply (G,A))
  have eqv (G : SimpleGraph (Fin n)) :
      (∀ v, h v ≤ (degreeInto (extendGraph G S) univ v : ℤ) ∧
            t v ≤ (degreeInto (seidel c (extendGraph G S)) univ v : ℤ)) ↔
      (h (Fin.last n) ≤ (S.card : ℤ) ∧ t (Fin.last n) ≤ (T.card : ℤ)) ∧
        ∀ v, (h v.castSucc - if v∈S then 1 else 0) ≤ (degreeInto G univ v : ℤ) ∧
          (t v.castSucc - if v∈T then 1 else 0) ≤ (degreeInto (seidel (oldSide c) G) univ v : ℤ) := by
    rw [switch_extension]
    constructor
    · intro all
      refine ⟨by simpa [last,T] using all (Fin.last n), ?_⟩
      intro v
      have hv := all v.castSucc
      simp only [old_degree, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hv
      exact ⟨sub_le_iff_le_add.mpr hv.1,sub_le_iff_le_add.mpr hv.2⟩
    · rintro ⟨good, all⟩ v
      induction v using Fin.lastCases with
      | last => simpa [last,T] using good
      | cast v =>
        simp only [old_degree, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact ⟨sub_le_iff_le_add.mp (all v).1,sub_le_iff_le_add.mp (all v).2⟩
  dsimp only
  by_cases good : h (Fin.last n) ≤ (S.card : ℤ) ∧ t (Fin.last n) ≤ (T.card : ℤ)
  · rw [if_pos good]
    apply sum_congr rfl
    intro G _
    exact if_congr ((eqv G).trans (and_iff_right good)) rfl rfl
  · rw [if_neg good]
    apply sum_eq_zero
    intro G _
    exact if_neg fun all => good ((eqv G).mp all).1

#print axioms pairedDegreeCount_succ

theorem pairedDegreeCount_zero (c : Finset (Fin 0)) (h t : Fin 0 → ℤ) :
    pairedDegreeCount c h t = 1 := by classical simp [pairedDegreeCount]

theorem pair_event_degree_count {k : ℕ} (s t : Finset (Fin (2*k)))
    (cs : s.card=k) (ct : t.card=k) (j : ℤ) :
    graphMass (sideEvent s j ∩ sideEvent t j) =
      (pairedDegreeCount (s ∆ t) (fun _ => (k:ℤ)+j) (fun _ => (k:ℤ)+j) : ℝ) *
        (2:ℝ)⁻¹^((2*k).choose 2) := by
  classical
  rw [joint_degrees _ _ _ cs ct, graphMass_count]
  congr 2
  rw [←Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  unfold pairedDegreeCount
  apply sum_congr rfl
  intro G _
  apply if_congr _ rfl rfl
  change ((∀ v, (k:ℝ)+j ≤ _) ∧ ∀ v, (k:ℝ)+j ≤ _) ↔ ∀ v, _ ∧ _
  constructor
  · rintro ⟨a,b⟩ v
    constructor
    · exact_mod_cast a v
    · exact_mod_cast b v
  · intro both
    constructor <;> intro v
    · exact_mod_cast (both v).1
    · exact_mod_cast (both v).2

#print axioms pair_event_degree_count
theorem second_moment_degree_count {k : ℕ} (s : Finset (Fin (2*k))) (cs : s.card=k) (j : ℤ) :
    ∃ t : ℕ → Finset (Fin (2*k)), (∀ i≤k, t i∈overlapFiber s i) ∧
      momentTwo k j = (k.centralBinom:ℝ) * ∑ i∈range (k+1), (k.choose i:ℝ)^2 *
        ((pairedDegreeCount (s ∆ t i) (fun _ => (k:ℤ)+j) (fun _ => (k:ℤ)+j) : ℝ) *
          (2:ℝ)⁻¹^((2*k).choose 2)) := by
  obtain ⟨t,mem,eq⟩ := second_moment_overlap j s cs
  refine ⟨t,mem,?_⟩
  rw [eq]
  congr 1
  apply sum_congr rfl
  intro i hi
  have card := (mem_powersetCard.mp (mem_filter.mp
    (mem i (Nat.le_of_lt_succ (mem_range.mp hi)))).1).2
  rw [pair_event_degree_count s (t i) cs card j]

#print axioms second_moment_degree_count
end FriendlyGraph

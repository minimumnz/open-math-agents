import EditRecordClasses
import MarginBoost

/-! # Counting each expansion class before the family mass doubles -/

namespace FriendlyGraph
open Finset FriendlyExpansion
open scoped Classical

theorem counted_growth {ι : Type*} (color : ℕ → ι) (gain : ι → ℝ) (positive : ∀ c, 0≤gain c)
    (mass : ℕ → ℝ) (t : ℕ) (step : ∀ i<t, mass i+gain (color i)≤ mass (i+1)) (c : ι) :
    mass 0 + classCount color t c * gain c ≤ mass t := by
  classical
  induction t with
  | zero => simp [classCount]
  | succ t ih =>
    have before := ih (fun i hi => step i (by omega))
    have last := step t (by omega)
    by_cases eq : color t=c
    · simp only [classCount_succ,eq,ite_true,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      rw [eq] at last; linarith
    · simp only [classCount_succ,if_neg eq,Nat.add_zero]
      linarith [positive (color t)]

/-- Immediately after the first crossing, each class has had at most one step
beyond the number affordable before crossing. The last gain may overshoot. -/
theorem crossing_count {ι : Type*} (color : ℕ → ι) (gain : ι → ℝ) (positive : ∀ c, 0<gain c)
    (mass : ℕ → ℝ) {t : ℕ} {ε : ℝ} (start : ε≤ mass 0) (before : mass t<2*ε)
    (steps : ∀ i<t, mass i+gain (color i)≤ mass (i+1)) (c : ι) :
    (classCount color (t+1) c:ℝ) < ε/gain c+1 := by
  have g := counted_growth color gain (fun j => (positive j).le) mass t steps c
  have base : (classCount color t c:ℝ) < ε/gain c := (lt_div_iff₀ (positive c)).mpr (by linarith)
  classical
  by_cases eq : color t=c <;> simp [classCount_succ,eq] <;> linarith

/-- A finite expansion schedule reaching twice the mass proves the corresponding
edit-neighborhood bound. Per-class costs need only cover counts below one plus
epsilon divided by the gain from a step of that class. -/
theorem neighborhood_at_crossing {ι : Type*} [Fintype ι] {n t : ℕ} {ε : ℝ}
    (A : ℕ → Set (SimpleGraph (Fin n))) (color : ℕ → ι) (K D : ι → ℕ) (gain : ι → ℝ)
    (positive : ∀ c, 0<gain c) (start : ε≤graphMass (A 0)) (before : graphMass (A t)<2*ε)
    (finish : 2*ε≤graphMass (A (t+1)))
    (steps : ∀ i<t, graphMass (A i)+gain (color i)≤graphMass (A (i+1)))
    (choices : ∀ i<t+1, manyPredecessors (K (color i)) (A i) (A (i+1)))
    (bound : ∀ c (s : ℕ), (s:ℝ)<ε/gain c+1 → editBudget n (K c) (D c) s) :
    2*ε ≤ graphMass (expand (editWithin (∑ c, D c)) (A 0)) := by
  apply finish.trans (graphMass_strict.monotone (class_neighborhood A color K D choices ?_))
  intro c
  exact bound c _ (crossing_count color gain positive (fun i => graphMass (A i)) start before steps c)

#print axioms neighborhood_at_crossing
end FriendlyGraph

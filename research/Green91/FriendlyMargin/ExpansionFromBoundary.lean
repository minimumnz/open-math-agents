import ExpansionAccounting

/-! # From many-edge boundary mass at each scale to neighborhood doubling -/

namespace FriendlyGraph
open Finset FriendlyExpansion Function
open scoped Classical

/-- An invariant family below the doubling threshold need only admit one
expansion class with the stated increment and edge choices. Finiteness forces a
first crossing, and per-class accounting bounds its edit distance. -/
theorem doubling_from_boundary {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} {ε : ℝ}
    (K D : ι → ℕ) (gain : ι → ℝ) (positive : ∀ c, 0<gain c)
    (bound : ∀ c (s : ℕ), (s:ℝ)<ε/gain c+1 → editBudget n (K c) (D c) s)
    (advance : ∀ A : Set (SimpleGraph (Fin n)), permInvariant A → ε≤graphMass A → graphMass A<2*ε →
      ∃ c B, permInvariant B ∧ graphMass A + gain c ≤ graphMass B ∧ manyPredecessors (K c) A B)
    (A : Set (SimpleGraph (Fin n))) (inv : permInvariant A) (start : ε≤graphMass A) :
    2*ε ≤ graphMass (expand (editWithin (∑ c, D c)) A) := by
  classical
  let S := {B : Set (SimpleGraph (Fin n)) // permInvariant B ∧ ε≤graphMass B}
  have available (B : S) : ∃ q : ι × S, graphMass B.1<2*ε →
      graphMass B.1 + gain q.1 ≤ graphMass q.2.1 ∧ manyPredecessors (K q.1) B.1 q.2.1 := by
    by_cases low : graphMass B.1<2*ε
    · obtain ⟨c,C,good,up,edges⟩ := advance B.1 B.2.1 B.2.2 low
      refine ⟨(c,⟨C,good,?_⟩),fun _ => ⟨up,edges⟩⟩
      linarith [B.2.2,positive c]
    · exact ⟨(Classical.arbitrary ι,B),fun h => (low h).elim⟩
  let next (B : S) := (available B).choose.2
  let state (i : ℕ) := next^[i] (⟨A,inv,start⟩ : S)
  let family (i : ℕ) := (state i).1
  let color (i : ℕ) := (available (state i)).choose.1
  have stage (i : ℕ) (low : graphMass (family i)<2*ε) :
      graphMass (family i)+gain (color i)≤graphMass (family (i+1)) ∧
        manyPredecessors (K (color i)) (family i) (family (i+1)) := by
    simpa only [family,state,Function.iterate_succ_apply',next,color] using (available (state i)).choose_spec low
  have crosses : ∃ t : ℕ, 2*ε≤graphMass (family t) := by
    by_contra! never
    have strict : StrictMono (fun i => graphMass (family i)) :=
      strictMono_nat_of_lt_succ fun i => by linarith [(stage i (never i)).1,positive (color i)]
    exact not_injective_infinite_finite family (fun a b eq => strict.injective (congrArg graphMass eq))
  let T := Nat.find crosses
  have finish : 2*ε≤graphMass (family T) := Nat.find_spec crosses
  have prior (i : ℕ) (hi : i<T) : graphMass (family i)<2*ε := lt_of_not_ge (Nat.find_min crosses hi)
  cases ht : T with
  | zero =>
    rw [ht] at finish
    exact finish.trans (graphMass_strict.monotone fun H h => ⟨H,h,edit_refl H⟩)
  | succ t =>
    rw [ht] at finish
    have early (i : ℕ) (hi : i≤t) := prior i (by omega)
    exact neighborhood_at_crossing family color K D gain positive start (early t le_rfl) finish
      (fun i hi => (stage i (early i hi.le)).1) (fun i hi => (stage i (early i (by omega))).2) bound

#print axioms doubling_from_boundary
end FriendlyGraph

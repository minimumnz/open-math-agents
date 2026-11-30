import FriendlyMomentLimit

/-! # Isoperimetric boosting for varying permutation-invariant labeled graph families -/

namespace FriendlyGraph
open Green91 Filter MeasureTheory Real Set FriendlyExpansion
open scoped Topology

/-- The full iterated neighborhood lies in one maximum-degree edit ball, by the
triangle inequality. No path decomposition of an arbitrary edit is required. -/
theorem iterated_edits {n r : ℕ} (A : Set (SimpleGraph (Fin n))) (k : ℕ) :
    (expand (editWithin r))^[k] A ⊆ expand (editWithin (k*r)) A := by
  induction k with
  | zero =>
    intro G h
    exact ⟨G,h,edit_refl G⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul]
    rintro H ⟨K,hK,d⟩
    obtain ⟨G,mem,d'⟩ := ih hK
    exact ⟨G,mem,edit_triangle d' d⟩

def realNeighborhood {n : ℕ} (A : Set (SimpleGraph (Fin n))) (radius : ℝ) :
    Set (SimpleGraph (Fin n)) := {H | ∃ G∈A, ∀ v, ((editedNeighbors H G v).card:ℝ) ≤ radius}

/-- For any sequence of invariant graph families having mass bounded below,
every fixed positive multiple of sqrt(m) suffices to expand it to mass tending
to one on 2m vertices, assuming sub-square-root doubling. -/
theorem invariant_neighborhood_limit (growth : expansionInput)
    (A : (m : ℕ) → Set (SimpleGraph (Fin (2*m)))) (invar : ∀ m, permInvariant (A m))
    {δ a : ℝ} (posδ : 0<δ) (posa : 0<a) (lower : ∀ᶠ m in atTop, δ≤graphMass (A m)) :
    Tendsto (fun m : ℕ => graphMass (realNeighborhood (A m) (a*√m))) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    let ε := min ((1-t)/2) δ
    have ep : 0<ε := lt_min (by linarith) posδ
    obtain ⟨k,power⟩ := pow_unbounded_of_one_lt ((1/2:ℝ)/ε) (by norm_num : (1:ℝ)<2)
    let L := 2*k+1
    have lp : 0<(L:ℝ) := by unfold L; positivity
    let η : ℝ := a/(2*L)
    have positive : 0<η := by dsimp [η]; positivity
    filter_upwards [lower,growth η positive] with m hm radii
    obtain ⟨r,hr,small,g⟩ := radii
    have e := invariant_boost hr g (invar m) ((div_lt_iff₀ ep).mp power).le ((min_le_right _ _).trans hm)
    have sqrtle : √(2*m:ℕ) ≤ 2*√(m:ℝ) := by
      push_cast; rw [sqrt_mul (by norm_num : 0≤(2:ℝ))]
      exact mul_le_mul_of_nonneg_right (by norm_num [sqrt_le_iff]) (sqrt_nonneg _)
    have cover : (L:ℝ)*r ≤ a*√m := by
      calc _ ≤ (L:ℝ)*(η*√(2*m:ℕ)) := mul_le_mul_of_nonneg_left small lp.le
           _ ≤ (L:ℝ)*(η*(2*√(m:ℝ))) := by gcongr
           _ = _ := by dsimp [η]; field_simp
    have incl : (expand (editWithin r))^[L] (A m) ⊆ realNeighborhood (A m) (a*√m) := by
      intro H h
      obtain ⟨G,hG,d⟩ := iterated_edits _ L h
      refine ⟨G,hG,fun v => ?_⟩
      exact (show ((editedNeighbors H G v).card:ℝ) ≤ (L:ℝ)*r by exact_mod_cast edit_symm d v).trans cover
    have final := e.trans (graphMass_strict.monotone incl)
    have le : ε ≤ (1-t)/2 := min_le_left _ _
    linarith
  · intro t ht
    exact Eventually.of_forall fun _ => ((graphMass_strict.monotone (subset_univ _)).trans_eq (graphMass_univ _)).trans_lt ht

#print axioms invariant_neighborhood_limit
end FriendlyGraph

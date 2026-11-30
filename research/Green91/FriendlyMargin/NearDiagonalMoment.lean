import NearDiagonal

/-! # Bounding both near-diagonal tails of the friendly second moment -/

namespace FriendlyGraph
open Finset Real

/-- Only overlaps bounded away from both endpoints still need a joint-probability
estimate. The two tails already obey the required first-moment bound. -/
theorem second_moment_away_from_ends {η : ℝ} (pos : 0<η) :
    ∃ δ : ℝ, 0<δ ∧ ∀ (k : ℕ) (m : ℝ) (s : Finset (Fin (2*k))), s.card=k →
      ∃ t : ℕ → Finset (Fin (2*k)), (∀ j≤k, t j∈overlapFiber s j) ∧
        momentTwo k m ≤ 2*(1+η)^k*momentOne k m + (k.centralBinom:ℝ)*
          ∑ j∈(range (k+1)).filter (fun j : ℕ => δ*k<(j:ℝ) ∧ δ*k<((k-j:ℕ):ℝ)),
            (k.choose j:ℝ)^2 * graphMass (sideEvent s m ∩ sideEvent (t j) m) := by
  classical
  obtain ⟨δ,dpos,count⟩ := small_overlap_count pos
  refine ⟨δ,dpos,?_⟩
  intro k m s card
  obtain ⟨t,rep,total⟩ := second_moment_overlap m s card
  refine ⟨t,rep,?_⟩
  let S := (range (k+1)).filter (fun j : ℕ => (j:ℝ)≤δ*k)
  let R := S.image (k-·)
  let I := (range (k+1)).filter (fun j : ℕ => δ*k<(j:ℝ) ∧ δ*k<((k-j:ℕ):ℝ))
  let p := graphMass (sideEvent s m)
  let w (j : ℕ) := (k.choose j:ℝ)^2
  let f (j : ℕ) := w j * graphMass (sideEvent s m ∩ sideEvent (t j) m)
  have pn : 0≤p := ENNReal.toReal_nonneg
  have fn (j : ℕ) : 0≤f j := mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have ub (j : ℕ) : f j ≤ w j*p := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact graphMass_strict.monotone Set.inter_subset_left
  have tail (T : Finset ℕ) (h : ∑ j∈T, w j ≤ (1+η)^k) : ∑ j∈T, f j ≤ (1+η)^k*p := by
    calc _ ≤ ∑ j∈T, w j*p := sum_le_sum fun j _ => ub j
         _ = _ := (sum_mul ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_right h pn
  have low := tail S (count k)
  have high : ∑ j∈R, f j ≤ (1+η)^k*p := by
    apply tail
    calc _ = ∑ j∈S, w (k-j) := by
               apply sum_image
               intro a ha b hb he
               change k-a=k-b at he
               have ha' := mem_range.mp (mem_filter.mp ha).1
               have hb' := mem_range.mp (mem_filter.mp hb).1
               omega
         _ = ∑ j∈S, w j := sum_congr rfl fun j hj => by
               dsimp [w]; rw [Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1))]
         _ ≤ _ := count k
  have cover : range (k+1) ⊆ (S∪R)∪I := by
    intro j hj
    have jk := Nat.le_of_lt_succ (mem_range.mp hj)
    by_cases a : (j:ℝ)≤δ*k
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj,a⟩))
    by_cases b : ((k-j:ℕ):ℝ)≤δ*k
    · apply mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨k-j,?_,by omega⟩))
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),b⟩
    exact mem_union_right _ (mem_filter.mpr ⟨hj,lt_of_not_ge a,lt_of_not_ge b⟩)
  have combine (A B : Finset ℕ) : ∑ j∈A∪B, f j ≤ (∑ j∈A, f j)+(∑ j∈B, f j) := by
    have eq := sum_union_inter (s₁ := A) (s₂ := B) (f := f)
    linarith [show 0≤∑ j∈A∩B, f j from sum_nonneg fun j _ => fn j]
  have bounded : ∑ j∈range (k+1), f j ≤ 2*((1+η)^k*p) + ∑ j∈I, f j := by
    have h := sum_le_sum_of_subset_of_nonneg (f := f) cover (fun j _ _ => fn j)
    linarith [combine (S∪R) I,combine S R]
  rw [total,fixed_first_moment m s card]
  calc _ ≤ (k.centralBinom:ℝ)*(2*((1+η)^k*p)+∑ j∈I, f j) :=
             mul_le_mul_of_nonneg_left bounded (Nat.cast_nonneg _)
       _ = _ := by change _ = 2*(1+η)^k*((k.centralBinom:ℝ)*p)+_*(∑ j∈I, f j); ring

#print axioms second_moment_away_from_ends
end FriendlyGraph

import InfluenceSum

/-! # Extracting boundary probabilities from sensitivity moments -/

namespace FriendlyGraph
open Finset SimpleGraph FriendlyExpansion
open scoped Classical

abbrev SensitivityScale (n : ℕ) := Fin (Nat.log 2 (n.choose 2)+1)

theorem sensitivity_bound {n : ℕ} (A : Set (SimpleGraph (Fin n))) (G : SimpleGraph (Fin n)) :
    positiveSensitivity A G≤n.choose 2 := by
  unfold positiveSensitivity; split
  · omega
  · simpa using (card_edgeFinset_le_card_choose_two (G := sensitivityGraph A G))

theorem sensitivity_ge_iff {n k : ℕ} (pos : 0<k) (A : Set (SimpleGraph (Fin n))) (G : SimpleGraph (Fin n)) :
    k≤positiveSensitivity A G ↔ G∈boundarySlice A k := by
  unfold positiveSensitivity boundarySlice
  by_cases h : G∈A <;> simp [h,pos.ne']

/-- Dyadic layer bound for every nonnegative increasing function vanishing at zero.
The random variable is the number of returning edge flips outside the family. -/
theorem sensitivity_layer_bound {n : ℕ} (A : Set (SimpleGraph (Fin n))) (w : ℕ → ℝ)
    (zero : w 0=0) (mono : Monotone w) :
    uniformMean (fun G => w (positiveSensitivity A G)) ≤
      ∑ j : SensitivityScale n, w (2^(j.val+1))*graphMass (boundarySlice A (2^j.val)) := by
  classical
  let f (j : SensitivityScale n) (G : SimpleGraph (Fin n)) : ℝ :=
    if G∈boundarySlice A (2^j.val) then w (2^(j.val+1)) else 0
  have nonneg (k : ℕ) : 0≤w k := zero ▸ mono (Nat.zero_le k)
  have fn (j G) : 0≤f j G := by dsimp [f]; split <;> simp [nonneg]
  have major (G) : w (positiveSensitivity A G) ≤ ∑ j, f j G := by
    let x := positiveSensitivity A G
    by_cases iszero : x=0
    · change w x≤_; rw [iszero,zero]; exact sum_nonneg fun j _ => fn j G
    let j : SensitivityScale n := ⟨Nat.log 2 x,Nat.lt_succ_of_le (Nat.log_mono_right (sensitivity_bound A G))⟩
    have returns := (sensitivity_ge_iff (k := 2^j.val) (by positivity) A G).mp (Nat.pow_log_le_self 2 iszero)
    have local_bound : w x ≤ f j G := by
      dsimp only [f]; rw [if_pos returns]; exact mono (Nat.lt_pow_succ_log_self (by decide : 1<2) x).le
    exact local_bound.trans (single_le_sum (f := fun i => f i G) (fun i _ => fn i G) (mem_univ j))
  let p := (2:ℝ)⁻¹^n.choose 2
  have col (j : SensitivityScale n) : p*∑ G, f j G = w (2^(j.val+1))*graphMass (boundarySlice A (2^j.val)) := by
    rw [←event_mean]
    unfold uniformMean
    rw [mul_left_comm]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro G _
    by_cases h : G∈boundarySlice A (2^j.val) <;> simp [h,f]
  calc _ ≤ p*∑ G, ∑ j, f j G := mul_le_mul_of_nonneg_left (sum_le_sum fun G _ => major G) (by dsimp [p]; positivity)
       _ = ∑ j, p*∑ G, f j G := by rw [sum_comm,mul_sum]
       _ = _ := sum_congr rfl fun j _ => col j

theorem slice_of_moment {n : ℕ} (A : Set (SimpleGraph (Fin n))) (w : ℕ → ℝ)
    (zero : w 0=0) (mono : Monotone w) (g : SensitivityScale n → ℝ)
    (large : (∑ j, w (2^(j.val+1))*g j)<uniformMean (fun G => w (positiveSensitivity A G))) :
    ∃ j, g j ≤ graphMass (boundarySlice A (2^j.val)) := by
  by_contra! low
  have ub := sensitivity_layer_bound A w zero mono
  have compare : (∑ j : SensitivityScale n, w (2^(j.val+1))*graphMass (boundarySlice A (2^j.val))) ≤
      ∑ j, w (2^(j.val+1))*g j := by
    apply sum_le_sum; intro j _
    exact mul_le_mul_of_nonneg_left (low j).le (zero ▸ mono (Nat.zero_le _))
  exact (not_lt_of_ge (ub.trans compare)) large

#print axioms sensitivity_layer_bound
#print axioms slice_of_moment
end FriendlyGraph

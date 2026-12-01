import SensitivityMoments
import FriendlyMomentLimit

/-! # An explicit finite moment criterion for graph-family doubling -/

namespace FriendlyGraph
open Real Finset FriendlyExpansion Filter
open scoped Classical

/-- Floors of the two available bounds on each class of returning edits.
One extra unit suffices for the strict inequality in the many-choice bound. -/
noncomputable def classRadius (n k : ℕ) (rate : ℝ) :=
  let m := ⌈1/rate⌉₊+1
  min m (2*m*n/k+1)

theorem radius_budget {n k s : ℕ} {rate ε : ℝ} (kp : 0<k) (rp : 0<rate) (ep : 0<ε)
    (short : (s:ℝ)<ε/(ε*rate)+1) : editBudget n k (classRadius n k rate) s := by
  have cancel : ε/(ε*rate)=1/rate := by field_simp
  rw [cancel] at short
  let m := ⌈1/rate⌉₊+1
  have count : s≤ m := by
    have le : (s:ℝ) ≤ ((⌈1/rate⌉₊+1:ℕ):ℝ) := by push_cast; linarith [Nat.le_ceil (1/rate)]
    exact_mod_cast le
  change editBudget n k (min m (2*m*n/k+1)) s
  rcases le_total m (2*m*n/k+1) with small|large
  · rw [min_eq_left small]
    exact Or.inl ⟨kp,count⟩
  · rw [min_eq_right large]
    apply Or.inr
    calc 2*s*n ≤ 2*m*n := by gcongr
         _ < k*(2*m*n/k+1) := by
           exact (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self _) |>.trans_eq (Nat.mul_comm ..)

noncomputable def sensitivityRadius (n : ℕ) (rate : SensitivityScale n → ℝ) :=
  ∑ j, classRadius n (2^j.val) (rate j)

theorem doubles_of_moment_test {n : ℕ} (rate : SensitivityScale n → ℝ) (rp : ∀ j, 0<rate j)
    (test : ∀ (A : Set (SimpleGraph (Fin n))) (ε : ℝ), permInvariant A → 0<ε → ε≤1/4 →
      ε≤graphMass A → graphMass A<2*ε → ∃ w : ℕ → ℝ, w 0=0 ∧ Monotone w ∧
        ε*(∑ j : SensitivityScale n, w (2^(j.val+1))*rate j) <
          uniformMean (fun G => w (positiveSensitivity A G))) :
    doublesInvariant n (sensitivityRadius n rate) := by
  intro A inv ε ep small start
  apply doubling_from_sensitivity (fun j : SensitivityScale n => 2^j.val)
    (fun j => classRadius n (2^j.val) (rate j)) (fun j => ε*rate j)
    (fun j => mul_pos ep (rp j)) (fun j s => radius_budget (by positivity) (rp j) ep) _ A inv start
  intro B bi lo hi
  obtain ⟨w,zero,mono,h⟩ := test B ε bi ep small lo hi
  apply slice_of_moment B w zero mono
  convert h using 1
  rw [mul_sum]
  apply sum_congr rfl; intro j _; ring

/-- Sufficient to prove a lower bound for either the mean sensitivity or its
square root. The choice of which bound to use may depend on the graph family. -/
theorem doubles_of_sensitivity_moments {n : ℕ} (rate : SensitivityScale n → ℝ) (rp : ∀ j, 0<rate j)
    (test : ∀ (A : Set (SimpleGraph (Fin n))) (ε : ℝ), permInvariant A → 0<ε → ε≤1/4 →
      ε≤graphMass A → graphMass A<2*ε →
        ε*(∑ j : SensitivityScale n, (2:ℝ)^(j.val+1)*rate j) <
          uniformMean (fun G => (positiveSensitivity A G:ℝ)) ∨
        ε*(∑ j : SensitivityScale n, √((2:ℝ)^(j.val+1))*rate j) <
          uniformMean (fun G => √(positiveSensitivity A G:ℝ))) :
    doublesInvariant n (sensitivityRadius n rate) := by
  apply doubles_of_moment_test rate rp
  intro A ε inv ep small lo hi
  rcases test A ε inv ep small lo hi with high|high
  · refine ⟨(fun k => (k:ℝ)),by simp,fun _ _ h => Nat.cast_le.mpr h,?_⟩
    simpa using high
  · refine ⟨(fun k => √(k:ℝ)),by simp,fun _ _ h => sqrt_le_sqrt (by exact_mod_cast h),?_⟩
    simpa using high

#print axioms doubles_of_sensitivity_moments
end FriendlyGraph

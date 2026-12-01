import ExpansionSensitivityLimit
import ProposedRate

/-! # Green 91 expansion from the small-influence case of MSS Theorem 2.5 -/

namespace FriendlyGraph
open Real Filter
open scoped Topology

/-- The graph-cube specialization of the last assertion of Theorem 2.5.
The coordinate count is n.choose 2. For positive coordinate count, the fourth
power test is equivalent to a squared-influence sum at most that count to
the power -1/4. The variance of an indicator of mean p is p*(1-p). -/
def positiveTalagrand : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ n : ℕ, 2≤n → ∀ A : Set (SimpleGraph (Fin n)),
    (squaredInfluences A)^4*(n.choose 2:ℝ)≤1 →
    c*(graphMass A*(1-graphMass A))*√(log (n.choose 2:ℝ)) ≤
      uniformMean (fun G => √(positiveSensitivity A G:ℝ))

theorem cube_of_positive_talagrand (h : positiveTalagrand) : cubeSensitivityInput := by
  obtain ⟨c,cp,tal⟩ := h
  have pairs : Tendsto (fun n : ℕ => n.choose 2) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k+3)] with n large
    have eq : n.choose 2*2=n*(n-1) := by simpa using Nat.choose_succ_right_eq n 1
    have cube : 2≤n-1 := by omega
    have lower := Nat.mul_le_mul_left n cube
    omega
  have root := tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp pairs))
  intro M mp
  filter_upwards [root.eventually_gt_atTop (2*M/c),eventually_ge_atTop (2:ℕ)] with n high np
  intro A ε inv ep small lower upper low
  change 2*M/c<√(log (n.choose 2:ℝ)) at high
  have mult := (div_lt_iff₀ cp).mp high
  have half : 1/2≤1-graphMass A := by linarith
  have variance := mul_le_mul lower half (by norm_num : (0:ℝ)≤1/2) (ep.le.trans lower)
  have result := tal n np A low
  calc M*ε < c*(ε*(1/2))*√(log (n.choose 2:ℝ)) := by nlinarith [mul_lt_mul_of_pos_right mult ep]
       _ ≤ c*(graphMass A*(1-graphMass A))*√(log (n.choose 2:ℝ)) := by gcongr
       _ ≤ _ := result

theorem proposed_expansion_of_positive_talagrand (h : positiveTalagrand) :
    OMA.R_Green91_green_91_variants_all_friendly_R2.H4 :=
  expansion_of_positive_sensitivity (cube_of_positive_talagrand h)

#print axioms proposed_expansion_of_positive_talagrand
end FriendlyGraph

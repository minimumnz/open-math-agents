import SensitivityAsymptotics

/-! # Sub-square-root invariant graph expansion from positive sensitivity -/

namespace FriendlyGraph
open Real Finset Filter
open scoped Topology

noncomputable def squaredInfluences {n : ℕ} (A : Set (SimpleGraph (Fin n))) :=
  (∑ u : Fin n, ∑ v : Fin n, if u≠v then (edgeInfluence A u v)^2 else 0)/2

/-- The small-squared-influence consequence of the positive-sensitivity
inequality. The multiplier in the square-root moment need only diverge. -/
def cubeSensitivityInput : Prop := ∀ M : ℝ, 0<M → ∀ᶠ n : ℕ in atTop,
  ∀ (A : Set (SimpleGraph (Fin n))) (ε : ℝ), permInvariant A → 0<ε → ε≤1/4 →
    ε≤graphMass A → graphMass A<2*ε → (squaredInfluences A)^4*(n.choose 2:ℝ)≤1 →
      M*ε < uniformMean (fun G => √(positiveSensitivity A G:ℝ))

theorem expansion_of_positive_sensitivity (cube : cubeSensitivityInput) : expansionInput := by
  intro δ dp
  let κ := δ/272
  have kp : 0<κ := by dsimp [κ]; positivity
  let c := 10*√2/κ
  have cp : 0<c := by dsimp [c]; positivity
  have allOrders : ∀ᶠ n : ℕ in atTop, ∃ r : ℕ, 1≤r ∧ (r:ℝ)≤δ*√(n:ℝ) ∧ doublesInvariant n r := by
    filter_upwards [eventual_radius_budget dp,eventual_linear_budget kp,cube c cp,
      eventually_ge_atTop (2:ℕ)] with n radius threshold inequality np
    let L := Nat.log 2 n
    let N := (2:ℝ)^L
    let x := (√(2:ℝ))^L
    let T := κ*x
    let M := Nat.log 2 (n.choose 2)+1
    let rate := fun j : SensitivityScale n => dyadicRate L j.val T
    have tp : 0<T := by dsimp [T,x]; positivity
    have rp (j) : 0<rate j := dyadicRate_pos _ _ tp
    let i : SensitivityScale n := ⟨0,Nat.zero_lt_succ _⟩
    have one : 1≤classRadius n (2^i.val) (rate i) := by unfold classRadius; exact le_min (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _))
    have radiusPos : 1≤ sensitivityRadius n rate :=
      one.trans (single_le_sum (f := fun j : SensitivityScale n => classRadius n (2^j.val) (rate j))
        (fun _ _ => Nat.zero_le _) (mem_univ i))
    refine ⟨_,radiusPos,radius,doubles_of_sensitivity_moments rate rp ?_⟩
    intro A ε inv ep small lo hi
    by_cases high : ε*(∑ j : SensitivityScale n, (2:ℝ)^(j.val+1)*rate j) <
          uniformMean (fun G => (positiveSensitivity A G:ℝ))
    · exact Or.inl high
    apply Or.inr
    let X := uniformMean (fun G => (positiveSensitivity A G:ℝ))
    have Xpos : 0≤X := by dsimp [X,uniformMean]; positivity
    let limit := (M:ℝ)*(2*N/T)*weightBase^(L+2)
    have cost : (∑ j : SensitivityScale n, (2:ℝ)^(j.val+1)*rate j)≤limit :=
      linear_scale_cost (number_of_scales n) tp
    have limpos : 0≤limit := by dsimp [limit,N,weightBase]; positivity
    have xl : X≤limit :=
      (le_of_not_gt high).trans ((mul_le_mul_of_nonneg_left cost ep.le).trans
        (mul_le_of_le_one_left limpos (by linarith)))
    have lowPow : (2*X)^8 ≤ (n.choose 2:ℝ)^3 :=
      (pow_le_pow_left₀ (by positivity) (by linarith : 2*X≤2*limit) 8).trans threshold
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    have ne : a≠b := by intro eq; have := congrArg Fin.val eq; simp [a,b] at this
    have sq : squaredInfluences A=(2*X)^2/(n.choose 2:ℝ) := transitive_influence_square inv ne
    have atoms : 0<(n.choose 2:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos np)
    have necessary : (squaredInfluences A)^4*(n.choose 2:ℝ)≤1 := by
      rw [sq]
      calc _ = (2*X)^8/(n.choose 2:ℝ)^3 := by field_simp <;> ring
           _ ≤ _ := (div_le_one (by positivity)).mpr lowPow
    have growth := inequality A ε inv ep small lo hi necessary
    have rootCost : (∑ j : SensitivityScale n, √((2:ℝ)^(j.val+1))*rate j)≤c := by
      apply (sqrt_moment_cost M L tp).trans_eq
      dsimp [c,T,x]; rw [pow_succ]; field_simp
    exact (mul_le_mul_of_nonneg_left rootCost ep.le).trans_lt (by simpa [mul_comm c ε] using growth)
  exact (tendsto_atTop_mono (fun m : ℕ => by omega : ∀ m : ℕ, m≤2*m) tendsto_id).eventually allOrders

#print axioms expansion_of_positive_sensitivity
end FriendlyGraph

import MomentRates

/-! # Integer thresholds for the first and second moment estimates -/

namespace FriendlyGraph
open Real Set Filter FriendlyGaussian
open scoped Topology

noncomputable def fullPeak (γ : ℝ) := sSup (scoreValues γ 0 1)

theorem fullPeak_eq {γ v : ℝ} (h : VariationalConclusion γ v) (pos : 0≤firstPeak γ) :
    fullPeak γ=4*firstPeak γ := by
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨b,hb,x,y,eq⟩ := h.interior.1
    exact ⟨b,⟨by linarith [hb.1],by linarith [hb.2]⟩,x,y,eq⟩
  · rintro _ ⟨b,hb,x,y,rfl⟩
    exact global_score_bound h pos hb x y

theorem ceil_witness_count {n : ℕ} (t : ℝ) (G : SimpleGraph (Fin n)) :
    witnessCount (⌈t⌉ : ℤ) G = witnessCount t G := by
  unfold witnessCount
  congr 1
  apply Finset.filter_congr
  intro s _
  have e (v : Fin n) : (↑⌈t⌉ : ℝ) ≤ (Green91.friendliness G s v : ℝ) ↔ t ≤ (Green91.friendliness G s v : ℝ) := by
    rw [Int.cast_le,Int.ceil_le]
  simp only [e]

/-- Eventually the rounded parameter stays between the two chosen near-critical
parameters, uniformly separated from the critical point. -/
theorem rounded_window {a b : ℝ} (ab : a<b) : ∀ᶠ n : ℕ in atTop,
    0<√(n:ℝ) ∧ a ≤ (⌈a*√(n:ℝ)⌉:ℝ)/√(n:ℝ) ∧ (⌈a*√(n:ℝ)⌉:ℝ)/√(n:ℝ) ≤ b := by
  have pos : 0<b-a := by linarith
  have grow := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1/(b-a))
  filter_upwards [grow,eventually_gt_atTop (0:ℕ)] with n hn nz
  change 1/(b-a) ≤ √(n:ℝ) at hn
  have root := sqrt_pos.mpr (Nat.cast_pos.mpr nz : 0<(n:ℝ))
  refine ⟨root,(le_div_iff₀ root).mpr (Int.le_ceil _),(div_le_iff₀ root).mpr ?_⟩
  nlinarith [(div_le_iff₀ pos).mp hn,Int.ceil_lt_add_one (a*√(n:ℝ))]

noncomputable def momentOne (k : ℕ) (t : ℝ) := uniformMean (n := 2*k) (fun G => (witnessCount t G : ℝ))
noncomputable def momentTwo (k : ℕ) (t : ℝ) := uniformMean (n := 2*k) (fun G => (witnessCount t G : ℝ)^2)

/-- The lower half of the first-moment estimate and upper half of the second-moment
estimate on the integer lattice. Constants may depend on the window and on η;
they are uniform in the graph order and in the threshold on that window. -/
def latticeEstimates (center width : ℝ) : Prop :=
  (∃ A : ℝ, 0<A ∧ ∀ᶠ k : ℕ in atTop, ∀ j : ℤ,
    let γ := (j:ℝ)/√(k:ℝ)
    γ∈Icc (center-width) (center+width) → A*momentScale k (firstPeak γ) ≤ momentOne k j) ∧
  (∀ η : ℝ, 0<η → ∃ B : ℝ, 0<B ∧ ∀ᶠ k : ℕ in atTop, ∀ j : ℤ,
    let γ := (j:ℝ)/√(k:ℝ)
    γ∈Icc (center-width) (center+width) → momentTwo k j ≤
      B*((1+η)^k*momentOne k j+(centralWeight k)^2*exp ((k:ℝ)*fullPeak γ)))

theorem moments_from_lattice {center width : ℝ} (root : firstPeak center=0) (hw : 0<width)
    (hc : width<center) (var : ∀ γ∈Icc (center-width) (center+width), ∃ v, VariationalConclusion γ v)
    (est : latticeEstimates center width) : momentInput := by
  let a := center-width/2
  let b := center-width/4
  have ab : a<b := by dsimp [a,b]; linarith
  have ap : 0<a := by dsimp [a]; linarith
  have bc : b<center := by dsimp [b]; linarith
  let p := firstPeak b
  have pp : 0<p := by dsimp [p]; simpa [root] using firstPeak_strictAnti bc
  obtain ⟨A,Apos,first⟩ := est.1
  obtain ⟨B,Bpos,second⟩ := est.2 (exp p-1) (by linarith [one_lt_exp_iff.mpr pp])
  refine ⟨a/√2,B*(1/A+1/A^2),by positivity,by positivity,?_⟩
  filter_upwards [first,second,rounded_window ab,diagonal_absorption pp] with k low up bounds absorb
  let j : ℤ := ⌈a*√(k:ℝ)⌉
  let γ := (j:ℝ)/√(k:ℝ)
  have win : γ∈Icc (center-width) (center+width) := by
    change _ ≤ γ ∧ γ ≤ _
    have left : a≤γ := bounds.2.1
    have right : γ≤b := bounds.2.2
    dsimp [a,b] at left right; constructor <;> linarith
  have fp : p ≤ firstPeak γ := firstPeak_strictAnti.antitone bounds.2.2
  obtain ⟨v,V⟩ := var γ win
  have z := fullPeak_eq V (pp.le.trans fp)
  have Wpos : 0 < momentScale k (firstPeak γ) := by
    unfold momentScale centralWeight
    exact mul_pos (div_pos (Nat.cast_pos.mpr (Nat.centralBinom_pos _)) (by positivity)) (exp_pos _)
  have one := low j win
  have two := up j win
  change momentTwo k j ≤ B*((1+(exp p-1))^k*momentOne k j+centralWeight k^2*exp ((k:ℝ)*fullPeak γ)) at two
  rw [show 1+(exp p-1)=exp p by ring,z] at two
  have eq : centralWeight k^2*exp ((k:ℝ)*(4*firstPeak γ)) = momentScale k (firstPeak γ)^2 := by
    unfold momentScale; rw [mul_pow,←Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [eq] at two
  have Mpos := (mul_pos Apos Wpos).trans_le one
  have ratio := relative_moment_bound Apos Bpos.le Mpos Wpos.le one (absorb _ fp) two
  have t : targetMargin (a/√2) k = a*√(k:ℝ) := by
    unfold targetMargin; push_cast; rw [sqrt_mul (by norm_num : 0≤(2:ℝ))]
    field_simp
  have count (G : SimpleGraph (Fin (2*k))) : witnessCount j G=witnessCount (targetMargin (a/√2) k) G := by
    rw [t]; exact ceil_witness_count _ _
  simpa only [momentOne,momentTwo,count] using And.intro Mpos ratio

#print axioms moments_from_lattice
end FriendlyGraph

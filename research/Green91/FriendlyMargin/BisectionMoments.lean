import MarginBoost

/-! # The finite second-moment bound for friendly equipartitions -/

namespace FriendlyGraph
open Green91 Finset
open scoped Classical

noncomputable def witnessCount {n : ℕ} (m : ℝ) (G : SimpleGraph (Fin n)) : ℕ :=
  (univ.filter fun s : Finset (Fin n) => s.card=n/2 ∧ ∀ v, m≤(friendliness G s v:ℝ)).card

theorem witness_pos {n : ℕ} (m : ℝ) (G : SimpleGraph (Fin n)) :
    0<witnessCount m G ↔ hasEquipartition G m := by
  classical
  rw [equipartition_iff]
  simp [witnessCount,Finset.card_pos,Finset.Nonempty]

noncomputable def uniformMean {n : ℕ} (f : SimpleGraph (Fin n) → ℝ) : ℝ :=
  ((2:ℝ)⁻¹^n.choose 2) * ∑ G, f G

/-- Cauchy-Schwarz on the support of the counting variable. The normalizing
constant is the exact atom mass of the fair labeled graph law. -/
theorem moment_support (n : ℕ) (m : ℝ) :
    (uniformMean (n := n) (fun G => (witnessCount m G : ℝ)))^2 ≤
      graphMass {G : SimpleGraph (Fin n) | hasEquipartition G m} *
      uniformMean (fun G : SimpleGraph (Fin n) => (witnessCount m G : ℝ)^2) := by
  classical
  let X (G : SimpleGraph (Fin n)) : ℝ := witnessCount m G
  let S := univ.filter (fun G : SimpleGraph (Fin n) => hasEquipartition G m)
  have vanish {G : SimpleGraph (Fin n)} (h : ¬hasEquipartition G m) : X G=0 := by
    have e := fun p => h ((witness_pos m G).mp p)
    simp [X,Nat.eq_zero_of_not_pos e]
  have s1 : ∑ G ∈ S, X G = ∑ G, X G := by
    rw [sum_filter]; apply sum_congr rfl; intro G _
    split_ifs with h <;> simp [*]
  have s2 : ∑ G ∈ S, (X G)^2 = ∑ G, (X G)^2 := by
    rw [sum_filter]; apply sum_congr rfl; intro G _
    split_ifs with h <;> simp [*]
  have cauchy := sq_sum_le_card_mul_sum_sq (s := S) (f := X)
  rw [s1,s2] at cauchy
  have card : ({G : SimpleGraph (Fin n) | hasEquipartition G m} : Set _).ncard=S.card := by
    have same : (S : Set (SimpleGraph (Fin n))) = {G | hasEquipartition G m} := by ext; simp [S]
    rw [←same,Set.ncard_coe_finset]
  rw [graphMass_count,card]
  unfold uniformMean
  change (_ * ∑ G, X G)^2 ≤ _ * (_ * ∑ G, (X G)^2)
  calc _ = ((2:ℝ)⁻¹^n.choose 2)^2*(∑ G, X G)^2 := mul_pow _ _ _
       _ ≤ _ := by
         have e := mul_le_mul_of_nonneg_left cauchy (sq_nonneg ((2:ℝ)⁻¹^n.choose 2))
         convert e using 1 <;> first | rfl | ring

theorem moment_probability {n : ℕ} {m C : ℝ} (hC : 0<C)
    (first : 0<uniformMean (n := n) (fun G => (witnessCount m G : ℝ)))
    (second : uniformMean (n := n) (fun G => (witnessCount m G : ℝ)^2) ≤
      C*(uniformMean (n := n) (fun G => (witnessCount m G : ℝ)))^2) :
    1/C ≤ graphMass {G : SimpleGraph (Fin n) | hasEquipartition G m} := by
  have p := moment_support n m
  have pos : 0 ≤ graphMass {G : SimpleGraph (Fin n) | hasEquipartition G m} := ENNReal.toReal_nonneg
  have bound := p.trans (mul_le_mul_of_nonneg_left second pos)
  apply (div_le_iff₀ hC).mpr
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos first)).mp
  simpa only [one_mul,mul_assoc] using bound

#print axioms moment_probability
end FriendlyGraph

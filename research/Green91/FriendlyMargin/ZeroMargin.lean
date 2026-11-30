import DegreeAssociation

/-! # A finite first-moment bound from complementary degrees -/

namespace FriendlyGraph
open Finset
open scoped Classical

theorem total_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    degreeInto G univ v = G.degree v := by
  rw [←G.card_neighborFinset_eq_degree]
  unfold degreeInto; congr 1; ext; simp

theorem degree_half_mass {k : ℕ} (v : Fin (2*k)) :
    graphMass (degreeEvent v k)=1/2 := by
  classical
  let A := degreeEvent v (k:ℝ)
  let flip : Equiv.Perm (SimpleGraph (Fin (2*k))) :=
    ⟨(·ᶜ),(·ᶜ),compl_compl,compl_compl⟩
  have iff (G : SimpleGraph (Fin (2*k))) : G∈A ↔ flip G∈Aᶜ := by
    change ((k:ℝ) ≤ (degreeInto G univ v:ℝ)) ↔ ¬ ((k:ℝ) ≤ (degreeInto Gᶜ univ v:ℝ))
    simp only [total_degree,Nat.cast_le,SimpleGraph.degree_compl,Fintype.card_fin]
    have vertex := v.isLt
    omega
  have eq : graphMass A=graphMass Aᶜ := by
    rw [graphMass_count,graphMass_count]
    congr 2
    rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq]
    exact Nat.card_congr (flip.subtypeEquiv iff)
  rw [graphMass_compl] at eq
  change graphMass A=1/2
  linarith

theorem first_moment_zero_lower {k : ℕ} (s : Finset (Fin (2*k))) (card : s.card=k) :
    (k.centralBinom:ℝ)*(1/2)^(2*k) ≤ momentOne k 0 := by
  rw [first_moment_degrees 0 s card,add_zero]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [degree_half_mass,prod_const,card_univ,Fintype.card_fin] using
    (minimum_degree_product (n := 2*k) (k:ℝ))

#print axioms first_moment_zero_lower
end FriendlyGraph

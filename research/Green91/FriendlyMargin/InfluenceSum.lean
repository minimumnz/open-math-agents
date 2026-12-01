import GraphInfluence

/-! # Total and squared edge influences of invariant graph families -/

namespace FriendlyGraph
open Finset
open scoped Classical

theorem event_mean {n : ℕ} (A : Set (SimpleGraph (Fin n))) :
    uniformMean (fun G => if G∈A then 1 else 0)=graphMass A := by
  classical
  rw [graphMass_count,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [uniformMean,mul_comm]

/-- Ordered endpoints count each edge twice, and entering a set accounts for
one of the two directions of a flip. -/
theorem influence_sum {n : ℕ} (A : Set (SimpleGraph (Fin n))) :
    ∑ u : Fin n, ∑ v : Fin n, (if u≠v then edgeInfluence A u v else 0) =
      4*uniformMean (fun G => (positiveSensitivity A G:ℝ)) := by
  classical
  let f (G : SimpleGraph (Fin n)) (u v : Fin n) : ℝ := if u≠v ∧ G∈entering A u v then 1 else 0
  have edge (u v : Fin n) : (if u≠v then edgeInfluence A u v else 0)=
      2*uniformMean (fun G => f G u v) := by
    by_cases ne : u≠v
    · simp [ne,edgeInfluence_enter,f,event_mean]
    · simp [ne,f,uniformMean]
  have sumG (G : SimpleGraph (Fin n)) : ∑ u, ∑ v, f G u v = 2*(positiveSensitivity A G:ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (sensitivity_degree_sum A G)
    simpa [f] using h.symm
  let w := (2:ℝ)⁻¹^n.choose 2
  simp_rw [edge]
  change (∑ u, ∑ v, 2*(w*∑ G, f G u v))=4*(w*∑ G, (positiveSensitivity A G:ℝ))
  calc _ = (2*w) * ∑ u, ∑ v, ∑ G, f G u v := by simp_rw [mul_sum,mul_assoc]
       _ = (2*w) * ∑ G, ∑ u, ∑ v, f G u v := by
         congr 1
         calc _ = ∑ u, ∑ G, ∑ v, f G u v := sum_congr rfl fun _ _ => sum_comm
              _ = _ := sum_comm
       _ = _ := by simp only [sumG,←mul_sum]; ring

/-- Every coordinate has the same influence, so the squared sum for unordered
edges is exactly the square of the total influence divided by the edge count. -/
theorem transitive_influence_square {n : ℕ} {A : Set (SimpleGraph (Fin n))} (inv : permInvariant A)
    {a b : Fin n} (ne : a≠b) :
    (∑ u : Fin n, ∑ v : Fin n, if u≠v then (edgeInfluence A u v)^2 else 0)/2 =
      (2*uniformMean (fun G => (positiveSensitivity A G:ℝ)))^2/(n.choose 2:ℝ) := by
  classical
  let h := edgeInfluence A a b
  have uniform (u v : Fin n) (uv : u≠v) : edgeInfluence A u v=h := influences_equal inv uv ne
  have row (u : Fin n) (x : ℝ) : (∑ v : Fin n, if u≠v then x else 0)=((n:ℝ)-1)*x := by
    have neq : (univ.filter (fun v => u≠v)) = univ.erase u := by ext v; simp [ne_comm]
    rw [←sum_filter,neq]; simp
    have pos : 0<n := (Nat.zero_le _).trans_lt u.isLt
    simp [Nat.cast_sub (by omega : 1≤n)]
  have factor (p : ℕ) :
      (∑ u : Fin n, ∑ v : Fin n, if u≠v then (edgeInfluence A u v)^p else 0) =
          (n:ℝ)*((n:ℝ)-1)*h^p := by
    calc _ = ∑ u : Fin n, ∑ v : Fin n, if u≠v then h^p else 0 := by
               apply sum_congr rfl; intro u _
               apply sum_congr rfl; intro v _
               by_cases d : u≠v <;> simp [d,uniform]
         _ = _ := by simp only [row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have npos : 1≤n := (Nat.zero_le _).trans_lt a.isLt
  have coeff : (n:ℝ)*((n:ℝ)-1)=2*(n.choose 2:ℝ) := by
    have two : 2*(n.choose 2)=n*(n-1) := by
      simpa [Nat.mul_comm] using Nat.choose_succ_right_eq n 1
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub npos,Nat.cast_one] using congrArg (Nat.cast : ℕ → ℝ) two.symm
  have at1 := factor 1
  simp only [pow_one,influence_sum,coeff] at at1
  rw [factor,coeff]
  have total : 2*uniformMean (fun G => (positiveSensitivity A G:ℝ))=(n.choose 2:ℝ)*h := by linarith
  rw [total]
  by_cases zero : (n.choose 2:ℝ)=0
  · simp [zero]
  · field_simp <;> ring

#print axioms influence_sum
#print axioms transitive_influence_square
end FriendlyGraph

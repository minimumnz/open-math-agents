import ZeroMargin
import PairMoment

/-! # Exact one-vertex binomial tail and a finite first-moment lower bound -/

namespace FriendlyGraph
open Finset
open scoped Classical

theorem degree_last {n : ℕ} (G : SimpleGraph (Fin (n+1))) :
    degreeInto G univ (Fin.last n)=(lastNeighbors G).card := by
  classical
  unfold degreeInto lastNeighbors
  rw [card_filter,card_filter,Fin.sum_univ_castSucc]
  simp [SimpleGraph.adj_comm]

theorem degree_tail_count {n : ℕ} (v : Fin (n+1)) (h : ℝ) :
    graphMass (degreeEvent v h) =
      (2:ℝ)⁻¹^n * ∑ j∈(range (n+1)).filter (fun j : ℕ => h≤(j:ℝ)), (n.choose j:ℝ) := by
  classical
  let e := Equiv.swap (Fin.last n) v
  have swap : graphMass (degreeEvent v h) = graphMass (degreeEvent (Fin.last n) h) := by
    apply law_relabel e
    intro G
    have same : degreeInto (G.comap e) univ (Fin.last n) = degreeInto G univ v := by
      unfold degreeInto
      apply card_equiv e
      intro w; simp [e,SimpleGraph.comap_adj]
    change (h≤(degreeInto G univ v:ℝ)) ↔ (h≤(degreeInto (G.comap e) univ (Fin.last n):ℝ))
    rw [same]
  rw [swap,graphMass_count,←Nat.card_coe_set_eq]
  let F := (univ : Finset (Finset (Fin n))).filter (fun S => h≤(S.card:ℝ))
  let bij : {G : SimpleGraph (Fin (n+1)) // G∈degreeEvent (Fin.last n) h} ≃
      SimpleGraph (Fin n) × ↥F := {
    toFun := fun G => ((splitGraph n G.1).1,⟨lastNeighbors G.1,mem_filter.mpr ⟨mem_univ _,by
      rw [←degree_last]; exact G.2⟩⟩)
    invFun := fun ⟨G,S⟩ => ⟨extendGraph G S.1,by
      change h≤(degreeInto _ univ (Fin.last n):ℝ)
      rw [degree_last]
      have same := congrArg Prod.snd ((splitGraph n).apply_symm_apply (G,S.1))
      change lastNeighbors (extendGraph G S.1)=S.1 at same
      rw [same]; exact (mem_filter.mp S.2).2⟩
    left_inv := fun G => Subtype.ext ((splitGraph n).symm_apply_apply G.1)
    right_inv := fun ⟨G,S⟩ => by
      have pair := (splitGraph n).apply_symm_apply (G,S.1)
      apply Prod.ext
      · exact congrArg (fun p : SimpleGraph (Fin n) × Finset (Fin n) => p.1) pair
      · exact Subtype.ext (congrArg (fun p : SimpleGraph (Fin n) × Finset (Fin n) => p.2) pair) }
  have group : F.card = ∑ j∈(range (n+1)).filter (fun j : ℕ => h≤(j:ℝ)), n.choose j := by
    have maps : ∀ S∈F, S.card∈(range (n+1)).filter (fun j : ℕ => h≤(j:ℝ)) := by
      intro S hs
      exact mem_filter.mpr ⟨mem_range.mpr (by have := card_le_univ S; simp only [Fintype.card_fin] at this; omega),
        (mem_filter.mp hs).2⟩
    have sum := sum_fiberwise_of_maps_to maps (fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one] at sum
    rw [←sum]
    apply sum_congr rfl
    intro j hj
    have eq : F.filter (fun S => S.card=j)=(univ : Finset (Fin n)).powersetCard j := by
      ext S
      simp only [F,mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
      exact ⟨And.right,fun a => ⟨a ▸ (mem_filter.mp hj).2,a⟩⟩
    rw [eq,card_powersetCard,card_univ,Fintype.card_fin]
  have unit : (Nat.card (SimpleGraph (Fin n)):ℝ)*(2:ℝ)⁻¹^n.choose 2=1 := by
    simpa [graphMass_count,Nat.card_eq_fintype_card] using graphMass_univ n
  rw [Nat.card_congr bij,Nat.card_prod,Nat.card_eq_fintype_card (α := ↥F),Fintype.card_coe,
    group,Nat.choose_succ_succ,Nat.choose_one_right,pow_add]
  push_cast
  linear_combination (2:ℝ)⁻¹^n * (∑ j∈(range (n+1)).filter (fun j : ℕ => h≤(j:ℝ)), (n.choose j:ℝ)) * unit

noncomputable def degreeTail (n : ℕ) (h : ℝ) : ℝ :=
  (2:ℝ)⁻¹^n * ∑ j∈(range (n+1)).filter (fun j : ℕ => h≤(j:ℝ)), (n.choose j:ℝ)

theorem minimum_degree_tail_lower (n : ℕ) (h : ℝ) :
    degreeTail (n-1) h ^ n ≤ graphMass (minimumDegreeEvent (n := n) h) := by
  cases n with
  | zero =>
    have all : minimumDegreeEvent (n := 0) h=Set.univ := by
      ext G
      exact ⟨fun _ => Set.mem_univ _,fun _ v => Fin.elim0 v⟩
    simp [all,graphMass_univ]
  | succ n =>
    have bound := minimum_degree_product (n := n+1) h
    simp only [degree_tail_count,prod_const,card_univ,Fintype.card_fin] at bound
    simpa [degreeTail] using bound

theorem first_moment_tail_lower {k : ℕ} (s : Finset (Fin (2*k))) (card : s.card=k) (m : ℝ) :
    (k.centralBinom:ℝ)*degreeTail (2*k-1) (k+m)^(2*k) ≤ momentOne k m := by
  rw [first_moment_degrees m s card]
  exact mul_le_mul_of_nonneg_left (minimum_degree_tail_lower (2*k) (k+m)) (Nat.cast_nonneg _)

#print axioms first_moment_tail_lower
#print axioms degree_tail_count
end FriendlyGraph

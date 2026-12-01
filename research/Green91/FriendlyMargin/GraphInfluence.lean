import BoundarySensitivity
import PairMoment

/-! # Individual influences and positive sensitivity on the graph cube -/

namespace FriendlyGraph
open Finset SimpleGraph
open scoped Classical

theorem flip_involutive {n : ℕ} (u v : Fin n) : Function.Involutive (fun G => edgeFlip G u v) := by
  intro G
  ext a b
  change (¬(¬(_ ↔ _) ↔ _)) ↔ _
  tauto

noncomputable def flipEquiv {n : ℕ} (u v : Fin n) : Equiv.Perm (SimpleGraph (Fin n)) :=
  (flip_involutive u v).toPerm _

def entering {n : ℕ} (A : Set (SimpleGraph (Fin n))) (u v : Fin n) :
    Set (SimpleGraph (Fin n)) := {G | G∉A ∧ edgeFlip G u v∈A}

noncomputable def edgeInfluence {n : ℕ} (A : Set (SimpleGraph (Fin n))) (u v : Fin n) :=
  graphMass {G | ¬(G∈A ↔ edgeFlip G u v∈A)}

theorem edgeInfluence_enter {n : ℕ} (A : Set (SimpleGraph (Fin n))) (u v : Fin n) :
    edgeInfluence A u v=2*graphMass (entering A u v) := by
  let leave := {G | G∈A ∧ edgeFlip G u v∉A}
  have test (G : SimpleGraph (Fin n)) : G∈entering A u v ↔ flipEquiv u v G∈leave := by
    have flip : edgeFlip (edgeFlip G u v) u v=G := flip_involutive u v G
    change (G∉A ∧ edgeFlip G u v∈A) ↔ (edgeFlip G u v∈A ∧ edgeFlip (edgeFlip G u v) u v∉A)
    rw [flip]; tauto
  have eq : graphMass (entering A u v)=graphMass leave := by
    rw [graphMass_count,graphMass_count]; congr 2
    rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq]
    exact Nat.card_congr ((flipEquiv u v).subtypeEquiv test)
  have disjoint : Disjoint (entering A u v) leave := Set.disjoint_left.mpr fun _ e l => e.1 l.1
  have ev : {G | ¬(G∈A ↔ edgeFlip G u v∈A)}=entering A u v∪leave := by
    ext G; change ¬(_ ↔ _) ↔ (_ ∧ _) ∨ (_ ∧ _); tauto
  unfold edgeInfluence
  rw [ev,graphMass_count,Set.ncard_union_eq disjoint,Nat.cast_add,add_mul]
  rw [graphMass_count,graphMass_count] at eq
  rw [graphMass_count]; linarith

private theorem pairPerm {n : ℕ} {u v a b : Fin n} (uv : u≠v) (ab : a≠b) :
    ∃ e : Equiv.Perm (Fin n), e u=a ∧ e v=b := by
  let f := Equiv.swap u a
  have left : f u=a := Equiv.swap_apply_left ..
  have ne : a≠f v := fun h => uv (f.injective (left.trans h))
  refine ⟨f.trans (Equiv.swap (f v) b),?_,?_⟩
  · change Equiv.swap (f v) b (f u)=a
    rw [left,Equiv.swap_apply_of_ne_of_ne ne ab]
  · exact Equiv.swap_apply_left .. 

theorem influences_equal {n : ℕ} {A : Set (SimpleGraph (Fin n))} (inv : permInvariant A)
    {u v a b : Fin n} (uv : u≠v) (ab : a≠b) : edgeInfluence A u v=edgeInfluence A a b := by
  obtain ⟨e,eu,ev⟩ := pairPerm uv ab
  symm
  apply law_relabel e
  intro H
  change ¬(H∈A ↔ edgeFlip H a b∈A) ↔ ¬(H.comap e∈A ↔ edgeFlip (H.comap e) u v∈A)
  rw [edgeFlip_relabel,eu,ev,←inv e,←inv e]

noncomputable def positiveSensitivity {n : ℕ} (A : Set (SimpleGraph (Fin n))) (G : SimpleGraph (Fin n)) : ℕ :=
  if G∈A then 0 else (sensitivityGraph A G).edgeFinset.card

theorem sensitivity_degree_sum {n : ℕ} (A : Set (SimpleGraph (Fin n))) (G : SimpleGraph (Fin n)) :
    2*positiveSensitivity A G =
      ∑ u : Fin n, ∑ v : Fin n, if u≠v ∧ G∈entering A u v then 1 else 0 := by
  classical
  by_cases inside : G∈A
  · simp [positiveSensitivity,inside,entering]
  · rw [positiveSensitivity,if_neg inside,←sum_degrees_eq_twice_card_edges]
    apply sum_congr rfl
    intro u _
    rw [←card_neighborFinset_eq_degree]
    have eq : (sensitivityGraph A G).neighborFinset u =
        Finset.univ.filter (fun v => u≠v ∧ G∈entering A u v) := by
      ext v; rw [mem_neighborFinset,mem_filter]; simp [sensitivityGraph,entering,inside]
    rw [eq,card_filter]

#print axioms edgeInfluence_enter
#print axioms influences_equal
#print axioms sensitivity_degree_sum
end FriendlyGraph

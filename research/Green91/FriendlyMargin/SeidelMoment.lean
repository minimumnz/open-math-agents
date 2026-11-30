import FixedPartition

/-! # Seidel switching converts the fixed-partition event to a minimum degree bound -/

namespace FriendlyGraph
open Green91 Finset
open scoped Classical symmDiff

/-- Complement precisely the edges crossing the cut with side s. -/
def seidel {n : ℕ} (s : Finset (Fin n)) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj v w := if (w∈s ↔ v∈s) then G.Adj v w else ¬G.Adj v w
  symm := ⟨fun v w h => by
    by_cases a : v∈s <;> by_cases b : w∈s <;> simpa [a,b,G.adj_comm w v] using h⟩
  loopless := ⟨fun v => by simp⟩

theorem seidel_twice {n : ℕ} (s : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    seidel s (seidel s G)=G := by
  ext v w; by_cases h : w∈s ↔ v∈s <;> simp [seidel,h]

theorem seidel_comp {n : ℕ} (s t : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    seidel t (seidel s G) = seidel (s ∆ t) G := by
  ext v w
  by_cases a : v∈s <;> by_cases b : v∈t <;> by_cases c : w∈s <;> by_cases d : w∈t <;>
    simp [seidel,mem_symmDiff,a,b,c,d]

noncomputable def seidelEquiv {n : ℕ} (s : Finset (Fin n)) : Equiv.Perm (SimpleGraph (Fin n)) where
  toFun := seidel s
  invFun := seidel s
  left_inv := seidel_twice s
  right_inv := seidel_twice s

theorem seidel_degree {k : ℕ} (s : Finset (Fin (2*k))) (card : s.card=k)
    (G : SimpleGraph (Fin (2*k))) (v : Fin (2*k)) :
    (degreeInto (seidel s G) univ v:ℤ) = friendliness G s v + k := by
  classical
  let D := univ.filter (fun w : Fin (2*k) => ¬(w∈s ↔ v∈s))
  have opp : D.card=k := by
    by_cases h : v∈s
    · have eq : D=sᶜ := by ext; simp [D,h]
      rw [eq,card_compl,Fintype.card_fin,card]; omega
    · have eq : D=s := by ext; simp [D,h]
      rw [eq,card]
  have offset : (k:ℤ) = (D.card:ℤ) := by exact_mod_cast opp.symm
  rw [offset,signed_sum]
  simp only [degreeInto,mem_univ,and_true,D,card_filter,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_zero,Nat.cast_one,←sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases h : w∈s ↔ v∈s <;> by_cases e : G.Adj v w <;> simp [seidel,edgeSign,h,e]

def minimumDegreeEvent {n : ℕ} (h : ℝ) : Set (SimpleGraph (Fin n)) :=
  {G | ∀ v, h ≤ (degreeInto G univ v:ℝ)}

theorem seidel_event {k : ℕ} (s : Finset (Fin (2*k))) (card : s.card=k)
    (m : ℝ) (G : SimpleGraph (Fin (2*k))) :
    G∈sideEvent s m ↔ seidel s G∈minimumDegreeEvent ((k:ℝ)+m) := by
  change (∀ v, m ≤ _) ↔ ∀ v, (k:ℝ)+m ≤ _
  have identity (v : Fin (2*k)) : (degreeInto (seidel s G) univ v:ℝ) =
      (friendliness G s v:ℝ) + k := by exact_mod_cast seidel_degree s card G v
  simp only [identity,add_comm (k:ℝ) m,add_le_add_iff_right]

theorem uniform_seidel {n : ℕ} (s : Finset (Fin n)) {A B : Set (SimpleGraph (Fin n))}
    (iff : ∀ G, G∈A ↔ seidel s G∈B) : graphMass A=graphMass B := by
  have bij := (seidelEquiv s).subtypeEquiv iff
  rw [graphMass_count,graphMass_count]
  congr 2
  rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq]
  exact Nat.card_congr bij

theorem first_moment_degrees {k : ℕ} (m : ℝ) (s : Finset (Fin (2*k))) (card : s.card=k) :
    momentOne k m = (k.centralBinom:ℝ)*graphMass (minimumDegreeEvent (n := 2*k) (k+m)) := by
  rw [fixed_first_moment m s card,uniform_seidel s (seidel_event s card m)]

theorem joint_degrees {k : ℕ} (m : ℝ) (s t : Finset (Fin (2*k))) (cs : s.card=k) (ct : t.card=k) :
    graphMass (sideEvent s m ∩ sideEvent t m) =
    graphMass {G | G∈minimumDegreeEvent (k+m) ∧ seidel (s ∆ t) G∈minimumDegreeEvent (k+m)} := by
  apply uniform_seidel s
  intro G
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [seidel_event s cs,seidel_event t ct,←seidel_comp s t,seidel_twice]

#print axioms first_moment_degrees
#print axioms joint_degrees
end FriendlyGraph

import Mathlib

/-! Symmetrization for a graph avoiding triangles prescribed by vertex colours. -/
namespace CyclicLinkBound
open Finset SimpleGraph
variable {V C : Type*} [Fintype V] [DecidableEq V]

def Avoids (G : SimpleGraph V) (c : V → C) (forbidden : C → C → C → Prop) : Prop :=
  ∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a → ¬ forbidden (c a) (c b) (c d)

private def project (s t v : V) := if v = t then s else v

omit [Fintype V] in
private theorem clone_adj (G : SimpleGraph V) (s t v w : V) :
    (G.replaceVertex s t).Adj v w ↔ G.Adj (project s t v) (project s t w) := by
  unfold replaceVertex project
  split_ifs <;> simp_all

omit [Fintype V] in
theorem avoids_clone {G : SimpleGraph V} {c : V → C} {f : C → C → C → Prop}
    (ok : Avoids G c f) {s t : V} (col : c s = c t) : Avoids (G.replaceVertex s t) c f := by
  intro a b d ab bd da
  have same (v : V) : c (project s t v) = c v := by unfold project; split_ifs <;> simp_all
  simpa only [same] using ok _ _ _ ((clone_adj ..).mp ab) ((clone_adj ..).mp bd) ((clone_adj ..).mp da)

noncomputable def entry (G : SimpleGraph V) (v w : V) : ℤ := by
  classical exact if G.Adj v w then 1 else 0

noncomputable def row (G : SimpleGraph V) (v : V) : ℤ := ∑ w, entry G v w
noncomputable def energy (G : SimpleGraph V) : ℤ := ∑ v, row G v ^ 2

omit [DecidableEq V] in
private theorem row_degree (G : SimpleGraph V) [dg : DecidableRel G.Adj] (v : V) :
    row G v = G.degree v := by
  classical
  have inst : dg = Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dg
  have h : univ.filter (G.Adj v) = G.neighborFinset v := by ext w; simp
  unfold row entry
  change (∑ w, if G.Adj v w then (1 : ℤ) else 0) = ((G.neighborFinset v).card : ℤ)
  rw [← h, ← sum_filter]
  simp

omit [Fintype V] in
private theorem entry_clone (G : SimpleGraph V) (s t v w : V) :
    entry (G.replaceVertex s t) v w = entry G (project s t v) (project s t w) := by
  classical simp [entry, clone_adj]

private theorem row_shift (G : SimpleGraph V) (s t v : V) :
    row (G.replaceVertex s t) v = row G (project s t v) +
      entry G (project s t v) s - entry G (project s t v) t := by
  classical
  unfold row
  simp_rw [entry_clone]
  rw [← sum_erase_add _ _ (mem_univ t), ← sum_erase_add _ (entry G (project s t v)) (mem_univ t)]
  have h : ∀ w ∈ univ.erase t, project s t w = w := fun w hw => if_neg (mem_erase.mp hw).1
  rw [sum_congr rfl (fun w hw => by rw [h w hw])]
  simp [project]
  ring
  
private theorem equal_shift (G : SimpleGraph V) (s t : V) (hn : ¬G.Adj s t)
    (eq : row G s = row G t) (v : V) :
    row (G.replaceVertex s t) v = row G v + entry G v s - entry G v t := by
  rw [row_shift]
  by_cases hv : v = t
  · subst v
    have rev : ¬G.Adj t s := fun h => hn h.symm
    simpa [project, entry, hn, rev] using eq
  · simp [project, hv]

/-- Among equally large admissible graphs, maximize the sum of squared degrees.
Cloning two nonadjacent vertices in opposite directions then forces their
entire neighborhoods to agree, including neighbors of other colours. -/
theorem twins_of_extremal {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → C} {f : C → C → C → Prop} (ok : Avoids G c f)
    (maximal : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], Avoids H c f →
      H.edgeFinset.card ≤ G.edgeFinset.card)
    (tie : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], Avoids H c f →
      H.edgeFinset.card = G.edgeFinset.card → energy H ≤ energy G)
    {s t : V} (col : c s = c t) (hn : ¬G.Adj s t) (v : V) : G.Adj v s ↔ G.Adj v t := by
  classical
  have rev : ¬G.Adj t s := fun h => hn h.symm
  have ab := avoids_clone ok col
  have ba := avoids_clone ok col.symm
  have le1 := maximal _ ab
  have le2 := maximal _ ba
  have count1 := G.card_edgeFinset_replaceVertex_of_not_adj hn
  have count2 := G.card_edgeFinset_replaceVertex_of_not_adj rev
  have de : G.degree s = G.degree t := by omega
  have eq : row G s = row G t := by simp only [row_degree, de]
  have e1 := tie _ ab (by omega)
  have e2 := tie _ ba (by omega)
  unfold energy at e1 e2
  simp_rw [equal_shift G s t hn eq] at e1
  simp_rw [equal_shift G t s rev eq.symm] at e2
  have identity (w : V) : (row G w + entry G w s - entry G w t)^2 +
      (row G w + entry G w t - entry G w s)^2 =
      (row G w ^ 2 + row G w ^ 2) + 2*(entry G w s - entry G w t)^2 := by ring
  have h := add_le_add e1 e2
  rw [← sum_add_distrib, ← sum_add_distrib] at h
  simp_rw [identity] at h
  rw [sum_add_distrib] at h
  have single := single_le_sum (f := fun w => 2*(entry G w s - entry G w t)^2)
    (fun w _ => by positivity) (mem_univ v)
  have zero : entry G v s = entry G v t := by nlinarith
  by_contra! diff
  rcases diff with ⟨a,b⟩ | ⟨a,b⟩ <;> simp_all [entry]

/-- Every admissible graph can be symmetrized inside each colour, preserving
admissibility and weakly increasing the number of edges. -/
theorem exists_symmetrized {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → C} {f : C → C → C → Prop} (ok : Avoids G c f) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), Avoids H c f ∧
      G.edgeFinset.card ≤ H.edgeFinset.card ∧
      ∀ s t, c s = c t → ¬H.Adj s t → ∀ v, H.Adj v s ↔ H.Adj v t := by
  classical
  let pool := univ.filter (fun J : SimpleGraph V => Avoids J c f)
  have mem (J : SimpleGraph V) : J ∈ pool ↔ Avoids J c f := by simp [pool]
  let edges (J : SimpleGraph V) := J.edgeFinset.card
  obtain ⟨M, hm, best⟩ := exists_max_image pool edges ⟨G, (mem G).mpr ok⟩
  let winners := pool.filter (fun J => edges J = edges M)
  have inside (J : SimpleGraph V) : J ∈ winners ↔ Avoids J c f ∧ edges J = edges M := by
    simp [winners, mem]
  obtain ⟨H, hh, second⟩ := exists_max_image winners energy ⟨M, (inside M).mpr ⟨(mem M).mp hm,rfl⟩⟩
  obtain ⟨valid, same⟩ := (inside H).mp hh
  have maxH (J : SimpleGraph V) (hj : Avoids J c f) : edges J ≤ edges H :=
    (best J ((mem J).mpr hj)).trans_eq same.symm
  refine ⟨H, inferInstance, valid, ?_, ?_⟩
  · convert! maxH G ok using 1
    congr! 4
  intro s t hc hn v
  apply twins_of_extremal valid _ _ hc hn v
  · intro J _ hj
    convert! maxH J hj using 1
    congr! 4
  · intro J _ hj eq
    apply second J ((inside J).mpr ⟨hj, ?_⟩)
    convert! eq.trans same using 1
    congr! 4


section
omit [Fintype V] [DecidableEq V]

/-- The equivalence classes used to record the sizes and arrows of the reduced graph. -/
def twinSetoid (H : SimpleGraph V) (c : V → C) : Setoid V where
  r s t := c s = c t ∧ ∀ v, H.Adj v s ↔ H.Adj v t
  iseqv := ⟨fun _ => ⟨rfl, fun _ => Iff.rfl⟩,
    fun h => ⟨h.1.symm, fun v => (h.2 v).symm⟩,
    fun h k => ⟨h.1.trans k.1, fun v => (h.2 v).trans (k.2 v)⟩⟩

abbrev Group (H : SimpleGraph V) (c : V → C) := Quotient (twinSetoid H c)

def groupColor (H : SimpleGraph V) (c : V → C) : Group H c → C :=
  Quotient.lift c fun _ _ h => h.1

def groupGraph (H : SimpleGraph V) (c : V → C) : SimpleGraph (Group H c) where
  Adj a b := Quotient.liftOn₂ a b H.Adj (fun _ w s _ hv hw =>
    propext ((H.adj_comm ..).trans ((hv.2 w).trans ((H.adj_comm ..).trans (hw.2 s)))))
  symm := ⟨fun a b => Quotient.inductionOn₂ a b (fun _ _ h => h.symm)⟩
  loopless := ⟨fun a => Quotient.inductionOn a (fun v => H.loopless.irrefl v)⟩

/-- Within each colour the quotient is a clique. Inside each group the
original graph has no edges, and adjacency between groups is uniform. -/
theorem group_clique {H : SimpleGraph V} {c : V → C}
    (twins : ∀ s t, c s = c t → ¬H.Adj s t → ∀ v, H.Adj v s ↔ H.Adj v t)
    (a b : Group H c) (col : groupColor H c a = groupColor H c b) (ne : a ≠ b) :
    (groupGraph H c).Adj a b := by
  induction a, b using Quotient.inductionOn₂ with
  | _ s t =>
    change H.Adj s t
    by_contra hn
    exact ne (Quotient.sound ⟨col, twins s t col hn⟩)

theorem avoids_group {H : SimpleGraph V} {c : V → C} {f : C → C → C → Prop}
    (ok : Avoids H c f) : Avoids (groupGraph H c) (groupColor H c) f := by
  intro a b d
  induction a using Quotient.inductionOn with
  | _ s =>
    induction b using Quotient.inductionOn with
    | _ t =>
      induction d using Quotient.inductionOn with
      | _ v => exact ok s t v

/-- Cyclic links forbid rainbow triangles and triangles with two vertices
in one colour and the third in its successor. Every ordering of a triangle
is tested by Avoids, so only one orientation of the repeated pair is needed. -/
def forbiddenLink (a b d : Fin 3) : Prop :=
  (a ≠ b ∧ b ≠ d ∧ d ≠ a) ∨ (a = b ∧ d = a + 1)

/-- In the quotient, each group has at most one neighbor in its predecessor
colour. These unique neighbors define the partial arrows of the link model. -/
theorem unique_predecessor {H : SimpleGraph V} {c : V → Fin 3}
    (ok : Avoids H c forbiddenLink)
    (twins : ∀ s t, c s = c t → ¬H.Adj s t → ∀ v, H.Adj v s ↔ H.Adj v t)
    {p q r : Group H c} (pq : (groupGraph H c).Adj p q) (pr : (groupGraph H c).Adj p r)
    (same : groupColor H c q = groupColor H c r)
    (succ : groupColor H c p = groupColor H c q + 1) : q = r := by
  by_contra ne
  exact avoids_group ok q r p (group_clique twins q r same ne) pr.symm pq (Or.inr ⟨same,succ⟩)

private theorem aggregate {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (q : A → B) (g : B → ℤ) :
    ∑ a, g (q a) = ∑ b, ((univ.filter (fun a => q a = b)).card : ℤ) * g b := by
  classical
  calc
    _ = ∑ b, ∑ a ∈ univ.filter (fun a => q a = b), g (q a) := by
      simpa using (sum_fiberwise_eq_sum_filter univ univ q (fun a => g (q a))).symm
    _ = _ := by
      apply sum_congr rfl
      intro b _
      rw [sum_congr rfl (fun a ha => congrArg g (mem_filter.mp ha).2)]
      simp

end

/-- Exact edge accounting on the quotient. Each pair of adjacent groups
contributes the product of its two sizes; ordered pairs count each edge twice. -/
theorem weighted_group_count (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → C)
    [Fintype (Group H c)] [DecidableEq (Group H c)] :
    let q : V → Group H c := Quotient.mk _
    let weight (a : Group H c) : ℤ := (univ.filter (fun v => q v = a)).card
    2 * (H.edgeFinset.card : ℤ) =
      ∑ a, weight a * ∑ b, weight b * entry (groupGraph H c) a b := by
  classical
  intro q weight
  have lift (s t : V) : entry H s t = entry (groupGraph H c) (q s) (q t) := by
    unfold entry
    rfl
  have hand : 2 * (H.edgeFinset.card : ℤ) = ∑ v, row H v := by
    simp_rw [row_degree]
    exact_mod_cast H.sum_degrees_eq_twice_card_edges.symm
  rw [hand]
  unfold row
  simp_rw [lift]
  have inner (a : Group H c) := aggregate q (entry (groupGraph H c) a)
  simp_rw [inner]
  exact aggregate q (fun a => ∑ b, weight b * entry (groupGraph H c) a b)

#print axioms weighted_group_count
#print axioms exists_symmetrized
#print axioms group_clique
#print axioms unique_predecessor
end CyclicLinkBound

import ColoredSymmetrization
import WeightedArrows

namespace CyclicLinkBound.Arrows
variable {V : Type*}

/-- Give each group its neighbor in the next arrow colour if it exists. -/
noncomputable def nextGroup (H : SimpleGraph V) (c : V → Fin 3) (v : V) : Option V := by
  classical
  exact if h : ∃ u, H.Adj v u ∧ c u = c v+1 then some h.choose else none

private theorem next_iff {H : SimpleGraph V} {c : V → Fin 3}
    (uniq : ∀ v s t, H.Adj v s → H.Adj v t → c s = c v+1 → c t = c v+1 → s=t)
    (v u : V) : nextGroup H c v = some u ↔ H.Adj v u ∧ c u = c v+1 := by
  classical
  unfold nextGroup
  split
  next h =>
    obtain ⟨ha,hc⟩ := h.choose_spec
    exact ⟨fun e => Option.some.inj e ▸ ⟨ha,hc⟩,fun ⟨hu,cu⟩ => congrArg some (uniq _ _ _ ha hu hc cu)⟩
  next h => exact ⟨(fun e => by cases e), fun p => (h ⟨u,p⟩).elim⟩

/-- The actual twin quotient, with colours negated so arrows run forward,
admits a triangle-free arrow representation. This recovers every adjacency. -/
theorem quotient_assignment {G : SimpleGraph V} {c : V → Fin 3}
    (ok : Avoids G c forbiddenLink)
    (twins : ∀ s t, c s = c t → ¬G.Adj s t → ∀ v, G.Adj v s ↔ G.Adj v t) :
    let H := groupGraph G c
    let d (v : Group G c) := -groupColor G c v
    let F := nextGroup H d
    (∀ v u, F v = some u ↔ H.Adj v u ∧ d u = d v+1) ∧ noCycle F ∧
    ∀ v u, H.Adj v u ↔ (d v = d u ∧ v ≠ u) ∨ F v = some u ∨ F u = some v := by
  intro H d F
  have iff' (v u) : F v = some u ↔ H.Adj v u ∧ d u = d v+1 := by
    apply next_iff
    intro a b e ab ae cb ce
    apply unique_predecessor ok twins ab ae
    · exact neg_inj.mp (cb.trans ce.symm)
    · change -groupColor G c b = -groupColor G c a + 1 at cb
      generalize groupColor G c b = j at cb ⊢
      generalize groupColor G c a = i at cb ⊢
      fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  refine ⟨iff',?_,?_⟩
  · intro a b e ab be ea
    obtain ⟨hab,cab⟩ := (iff' a b).mp ab
    obtain ⟨hbe,cbe⟩ := (iff' b e).mp be
    obtain ⟨hea,cea⟩ := (iff' e a).mp ea
    apply avoids_group ok a b e hab hbe hea
    left
    have ne (v u : Group G c) (h : d u = d v+1) : groupColor G c v ≠ groupColor G c u := by
      intro eq
      have dd : d v = d u := congrArg Neg.neg eq
      rw [dd] at h
      generalize d u = i at h
      fin_cases i <;> contradiction
    exact ⟨ne _ _ cab,ne _ _ cbe,ne _ _ cea⟩
  · intro v u
    simp only [iff']
    constructor
    · intro adj
      have tri (i j : Fin 3) : i=j ∨ j=i+1 ∨ i=j+1 := by revert i j; decide
      rcases tri (d v) (d u) with eq|eq|eq
      · exact Or.inl ⟨eq,adj.ne⟩
      · exact Or.inr (Or.inl ⟨adj,eq⟩)
      · exact Or.inr (Or.inr ⟨adj.symm,eq⟩)
    · rintro (⟨eq,ne⟩|⟨adj,_⟩|⟨adj,_⟩)
      · exact group_clique twins v u (neg_inj.mp eq) ne
      · exact adj
      · exact adj.symm

open Finset
variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem mass_total (c : V → Fin 3) (m : V → ℤ) : ∑ i, mass c m i = ∑ x, m x := by
  unfold mass
  simpa using sum_fiberwise_eq_sum_filter univ univ c m

omit [DecidableEq V] in
private theorem internal_total (c : V → Fin 3) (m : V → ℤ) :
    ∑ i, internal c m i = ∑ x, m x * (mass c m (c x) - m x) := by
  classical
  rw [← mass_total c]
  apply sum_congr rfl
  intro i _
  unfold internal
  have identity (x) (h : x ∈ univ.filter (fun x => c x = i)) :
      m x * (mass c m (c x) - m x) = m x*(mass c m i-1) - m x*(m x-1) := by
    rw [(mem_filter.mp h).2]
    ring
  change _ = ∑ x ∈ univ.filter (fun x => c x = i), _
  rw [sum_congr rfl identity, sum_sub_distrib, ← sum_mul]
  rfl

private theorem one_arrow (F : V → Option V) (m : V → ℤ) (s : V) :
    (∑ t, if F s = some t then m s*m t else 0) = m s*optionalWeight m (F s) := by
  classical
  cases h : F s with
  | none => simp [optionalWeight]
  | some t => simp [optionalWeight]

/-- Splits the exact weighted adjacency sum into the within-colour and
between-colour terms used in the sharp bound. -/
theorem count_assignment (H : SimpleGraph V) (c : V → Fin 3) (F : V → Option V)
    (direction : ∀ v u, F v = some u → c u = c v+1)
    (adj : ∀ v u, H.Adj v u ↔ (c v = c u ∧ v ≠ u) ∨ F v = some u ∨ F u = some v)
    (m : V → ℤ) :
    (∑ a, m a * ∑ b, m b * entry H a b) = ∑ i, (internal c m i + 2*cross c m F i) := by
  classical
  let within (a b : V) : ℤ := if c b = c a then m a*m b else 0
  let arrow (a b : V) : ℤ := if F a = some b then m a*m b else 0
  have distinct (i : Fin 3) : i+1 ≠ i := by fin_cases i <;> decide
  have asym (i j : Fin 3) : j=i+1 → i≠j+1 := by revert i j; decide
  have part (a b : V) : m a*(m b*entry H a b) =
      ((within a b - (if b = a then m a*m a else 0)) + arrow a b) + arrow b a := by
    by_cases same : c a = c b
    · have ab : F a ≠ some b := fun h => distinct _ ((direction a b h).symm.trans same.symm)
      have ba : F b ≠ some a := fun h => distinct _ ((direction b a h).symm.trans same)
      by_cases eq : a = b
      · subst b; simp [within,arrow,entry,ab]
      · simp [within,arrow,entry,adj,same,eq,Ne.symm eq,ab,ba]
    · have ne : b ≠ a := fun e => same (congrArg c e.symm)
      by_cases ab : F a = some b
      · have ba : F b ≠ some a := fun h => asym _ _ (direction _ _ ab) (direction _ _ h)
        simp [within,arrow,entry,adj,same,Ne.symm same,ab,ba,ne]
      · by_cases ba : F b = some a <;> simp [within,arrow,entry,adj,same,Ne.symm same,ab,ba,ne,mul_comm]
  have withinSum (a : V) : ∑ b, within a b = m a*mass c m (c a) := by
    unfold within mass
    rw [mul_sum, sum_filter]
  have arrowSum (a : V) : ∑ b, arrow a b = m a * optionalWeight m (F a) := one_arrow F m a
  rw [sum_add_distrib, ← mul_sum, internal_total]
  change _ = _ + 2 * ∑ i, mass c (fun x => m x * optionalWeight m (F x)) i
  rw [mass_total]
  simp_rw [mul_sum, part, sum_add_distrib, sum_sub_distrib]
  rw [sum_comm (f := fun a b => arrow b a)]
  simp_rw [withinSum,arrowSum]
  simp only [sum_ite_eq', mem_univ, if_true]
  simp_rw [mul_sub, sum_sub_distrib]
  simp only [← mul_sum]
  ring

/-- On three classes of k vertices, a graph avoiding cyclic core triangles
has at most (5k²−k)/2 edges. The input graph is arbitrary. -/
theorem balanced_graph_bound (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin 3)
    (ok : Avoids G c forbiddenLink) {k : ℕ} (hk : 2 ≤ k)
    (bal : ∀ i, (univ.filter (fun x => c x = i)).card = k) :
    2*(G.edgeFinset.card : ℤ) ≤ 5*(k : ℤ)^2-k := by
  classical
  obtain ⟨H,di,valid,more,twins⟩ := exists_symmetrized ok
  let _ := di
  let Q := Group H c
  let _ : Fintype Q := Fintype.ofFinite _
  let q : V → Q := Quotient.mk _
  let d (v : Q) := -groupColor H c v
  let F := nextGroup (groupGraph H c) d
  let w (a : Q) := (univ.filter (fun x => q x = a)).card
  let m (a : Q) := (w a : ℤ)
  let S (i : Fin 3) := univ.filter (fun a => d a = i)
  have massNat (i : Fin 3) : ∑ a ∈ S i, w a = k := by
    have fib := sum_card_fiberwise_eq_card_filter (univ : Finset V) (S i) q
    calc
      _ = (univ.filter (fun x => q x ∈ S i)).card := fib
      _ = (univ.filter (fun x => c x = -i)).card := by
        congr 1
        ext x
        simp [S,d,q,groupColor,neg_eq_iff_eq_neg]
      _ = _ := bal _
  have nonempty (i : Fin 3) : (S i).Nonempty := by
    by_contra! empty
    have h := massNat i
    rw [empty] at h
    simp at h
    omega
  choose top member heavy using fun i => exists_max_image (S i) w (nonempty i)
  have col (i : Fin 3) : d (top i) = i := (mem_filter.mp (member i)).2
  have maxw (x : Q) : w x ≤ w (top (d x)) := heavy _ x (by simp [S])
  obtain ⟨encode,safe,adj⟩ := quotient_assignment valid twins
  have dir (a b : Q) (h : F a = some b) : d b = d a + 1 := ((encode a b).mp h).2
  have equal (i : Fin 3) : mass d m i = k := by
    unfold mass m
    exact_mod_cast massNat i
  have bound := all_assignments col dir safe w maxw equal (by exact_mod_cast hk)
  have edges := weighted_group_count H c
  have count := count_assignment (groupGraph H c) d F dir adj m
  have same : 2*(H.edgeFinset.card : ℤ) =
      ∑ i, (internal d m i + 2*cross d m F i) := edges.trans count
  have le : (G.edgeFinset.card : ℤ) ≤ H.edgeFinset.card := by exact_mod_cast more
  exact (mul_le_mul_of_nonneg_left le (by decide : (0:ℤ) ≤ 2)).trans (same.le.trans bound)

#print axioms quotient_assignment
#print axioms count_assignment
#print axioms balanced_graph_bound
end CyclicLinkBound.Arrows

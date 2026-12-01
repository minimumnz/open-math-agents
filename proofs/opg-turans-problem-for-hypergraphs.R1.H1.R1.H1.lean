import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1_H1_R1

-- Credit: @minimumnz

namespace CyclicLinkBound

/-- Sources and destinations: false = largest group, true = alternative group. -/
def action (i : Fin 5) (s : Bool) : Option Bool :=
  match i.val, s with
  | 1, false | 3, true => some true
  | 2, false | 4, true => none
  | _, _ => some false

abbrev Pattern := Fin 5 × Fin 5 × Fin 5
def noTriangle (p : Pattern) : Bool :=
  [false,true].all fun s => ((action p.1 s).bind (action p.2.1) |>.bind (action p.2.2)) != some s
def rank : Option Bool → ℕ
  | none => 0
  | some true => 1
  | some false => 2
def dominates (p q : Pattern) : Bool :=
  [false,true].all fun s =>
    decide (rank (action q.1 s) ≤ rank (action p.1 s) ∧
      rank (action q.2.1 s) ≤ rank (action p.2.1 s) ∧
      rank (action q.2.2 s) ≤ rank (action p.2.2 s))
def rotate (p : Pattern) : Pattern := (p.2.1,p.2.2,p.1)
def patterns : List Pattern := [(2,0,0),(4,0,1),(3,3,1),(1,1,1)]
theorem four_cases : ∀ a b c : Fin 5, noTriangle (a,b,c) = true →
    (patterns.any fun p => dominates p (a,b,c) || dominates (rotate p) (a,b,c) ||
      dominates (rotate (rotate p)) (a,b,c)) = true := by decide +kernel

/-- Twice the gap between the claimed link bound and the edge count of a pattern.
    The argument loss counts missing cross-edges relative to always choosing the largest target. -/
def gap (k a b c u v w loss : ℤ) : ℤ :=
  2*k^2+2*k+a*(a-1)+b*(b-1)+c*(c-1)+u*(u-1)+v*(v-1)+w*(w-1)-
    2*(k*(a+b+c)-loss)
private theorem consecutive (t : ℤ) : 0 ≤ t*(t+1) := by
  by_cases h : 0≤t
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
private theorem falling (t : ℤ) : 0 ≤ t*(t-1) := by
  simpa [mul_comm] using consecutive (t-1)

theorem case_one (k a b c u v w : ℤ) : 0 ≤ gap k a b c u v w (a*b) := by
  unfold gap
  nlinarith [consecutive (k-a-b),consecutive (k-c),falling u,falling v,falling w]

theorem case_two (k a b c u v w : ℤ) (hu : 0≤u) (hc : c≤k) :
    0 ≤ gap k a b c u v w (u*b+c*(a-u)) := by
  unfold gap
  nlinarith [consecutive (k-a-c),consecutive (k-b-u),falling v,falling w,mul_nonneg hu (sub_nonneg.mpr hc)]

theorem case_three (k a b c u v w : ℤ) (hu : 0≤u) (hv : 0≤v)
    (hw : w≤c) (hc : c≤k) (huw : u+w≤k) (hvw : v+w≤k) :
    0 ≤ gap k a b c u v w (u*(b-v)+v*(c-w)+c*(a-u)) := by
  have h : 0 ≤ u*(k-c)+v*(c-w)-u*v := by
    by_cases cmp : u≤v
    · nlinarith [mul_nonneg (sub_nonneg.mpr cmp) (sub_nonneg.mpr hw),
        mul_nonneg hu (show 0≤k-w-v by omega)]
    · nlinarith [mul_nonneg (show 0≤u-v by omega) (sub_nonneg.mpr hc),
        mul_nonneg hv (show 0≤k-w-u by omega)]
  unfold gap
  nlinarith [consecutive (k-a-c),consecutive (k-b-u),falling v,falling w]

theorem case_four (k a b c u v w : ℤ) (hk : 2≤k)
    (h1 : u≤a) (h2 : v≤b) (h3 : w≤c)
    (h4 : a+u≤k) (h5 : b+v≤k) (h6 : c+w≤k) :
    0 ≤ gap k a b c u v w (a*(b-v)+b*(c-w)+c*(a-u)) := by
  unfold gap
  nlinarith [mul_nonneg (show 0≤k by omega) (show 0≤k-2 by omega),
    sq_nonneg ((k-a-u)-(b-v)),sq_nonneg ((k-b-v)-(c-w)),sq_nonneg ((k-c-w)-(a-u)),
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
    mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3),
    mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h1)]
end CyclicLinkBound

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

end CyclicLinkBound

namespace CyclicLinkBound.Arrows
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def noCycle (F : V → Option V) : Prop :=
  ∀ a b d, F a = some b → F b = some d → F d ≠ some a

def fits (next : V → V → Prop) (F : V → Option V) : Prop :=
  ∀ s x, F s = some x → next s x

def score (w : V → ℕ) (F : V → Option V) := ∑ s, w s * (F s).elim 0 w

def favored (fav : V → V) (F : V → Option V) :=
  ∑ s, if F s = some (fav s) then 1 else 0

omit [Fintype V] in
/-- Redirecting s to a distinct vertex y can create a directed triangle
only if there is already a two-step return path from y to s. -/
theorem redirect_safe {F : V → Option V} (safe : noCycle F) {s y : V} (ne : y ≠ s)
    (noReturn : ¬ ∃ z, F y = some z ∧ F z = some s) :
    noCycle (Function.update F s (some y)) := by
  let G := Function.update F s (some y)
  have hit : G s = some y := Function.update_self ..
  have off (v : V) (hv : v ≠ s) : G v = F v := Function.update_of_ne hv ..
  have blocked (z : V) (h : G y = some z) (k : G z = some s) : False := by
    by_cases zs : z = s
    · subst z
      exact ne (Option.some.inj (hit.symm.trans k))
    · exact noReturn ⟨z, (off y ne).symm.trans h, (off z zs).symm.trans k⟩
  intro a b d ab bd da
  change G a = some b at ab
  change G b = some d at bd
  change G d = some a at da
  by_cases ha : a = s
  · subst a
    exact blocked d ((Option.some.inj (hit.symm.trans ab)) ▸ bd) da
  by_cases hb : b = s
  · subst b
    exact blocked a ((Option.some.inj (hit.symm.trans bd)) ▸ da) ab
  by_cases hd : d = s
  · subst d
    exact blocked b ((Option.some.inj (hit.symm.trans da)) ▸ ab) bd
  exact safe a b d ((off a ha).symm.trans ab) ((off b hb).symm.trans bd) ((off d hd).symm.trans da)

/-- An optimal partial arrow map can be chosen so that every exceptional
source lies two steps downstream from its favorite target. -/
theorem optimal_favorites (next : V → V → Prop) (w : V → ℕ) (fav : V → V)
    (legal : ∀ s, next s (fav s)) (ne : ∀ s, fav s ≠ s)
    (heavy : ∀ s t, next s t → w t ≤ w (fav s)) :
    ∃ F : V → Option V, fits next F ∧ noCycle F ∧
      (∀ J, fits next J → noCycle J → score w J ≤ score w F) ∧
      ∀ s, F s ≠ some (fav s) → ∃ z, F (fav s) = some z ∧ F z = some s := by
  classical
  let pool := univ.filter (fun F => fits next F ∧ noCycle F)
  have mem (F) : F ∈ pool ↔ fits next F ∧ noCycle F := by simp [pool]
  have h0 : (fun _ => none) ∈ pool := (mem _).mpr (by simp [fits, noCycle])
  obtain ⟨M, hm, top⟩ := exists_max_image pool (score w) ⟨_,h0⟩
  let best := pool.filter (fun F => score w F = score w M)
  have bm (F) : F ∈ best ↔ (fits next F ∧ noCycle F) ∧ score w F = score w M := by simp [best, mem]
  obtain ⟨F, hF, prefer⟩ := exists_max_image best (favored fav) ⟨M,(bm M).mpr ⟨(mem M).mp hm,rfl⟩⟩
  obtain ⟨⟨hf, safe⟩, eq⟩ := (bm F).mp hF
  refine ⟨F, hf, safe, fun J hj sj => (top J ((mem J).mpr ⟨hj,sj⟩)).trans_eq eq.symm, ?_⟩
  intro s ex
  by_contra noReturn
  let J := Function.update F s (some (fav s))
  have hit : J s = some (fav s) := Function.update_self ..
  have off (v : V) (hv : v ≠ s) : J v = F v := Function.update_of_ne hv ..
  have hj : fits next J := by
    intro a b h
    by_cases ha : a = s
    · subst a
      simpa [← Option.some.inj (hit.symm.trans h)] using legal s
    · exact hf a b ((off a ha).symm.trans h)
  have sj := redirect_safe safe (ne s) noReturn
  have inc : score w F ≤ score w J := by
    apply sum_le_sum
    intro v _
    by_cases hv : v = s
    · subst v
      rw [hit]
      apply Nat.mul_le_mul_left
      cases hs : F s with
      | none => exact Nat.zero_le _
      | some t => exact heavy s t (hf s t hs)
    · rw [off v hv]
  have tied := le_antisymm (top J ((mem J).mpr ⟨hj,sj⟩)) (eq ▸ inc)
  have better := prefer J ((bm J).mpr ⟨⟨hj,sj⟩,tied⟩)
  unfold favored at better
  rw [← sum_erase_add _ _ (mem_univ s), ← sum_erase_add _ (fun v => if F v = some (fav v) then 1 else 0) (mem_univ s)] at better
  have same : ∀ v ∈ univ.erase s, J v = F v := fun v hv => off v (mem_erase.mp hv).1
  have rest : (∑ v ∈ univ.erase s, if J v = some (fav v) then 1 else 0) =
      ∑ v ∈ univ.erase s, if F v = some (fav v) then 1 else 0 := by
    apply sum_congr rfl
    intro v hv
    rw [same v hv]
  rw [rest] at better
  simp [hit,ex] at better

omit [Fintype V] [DecidableEq V] in
/-- If the favorite is constant on a colour class, at most one source in
that class can fail to choose it. -/
theorem unique_exception {F : V → Option V} {fav : V → V}
    (blocked : ∀ s, F s ≠ some (fav s) → ∃ z, F (fav s) = some z ∧ F z = some s)
    {s t : V} (same : fav s = fav t) (hs : F s ≠ some (fav s))
    (ht : F t ≠ some (fav t)) : s = t := by
  obtain ⟨a,fa,as'⟩ := blocked s hs
  obtain ⟨b,fb,bt⟩ := blocked t ht
  rw [same] at fa
  obtain rfl : a = b := Option.some.inj (fa.symm.trans fb)
  exact Option.some.inj (as'.symm.trans bt)

end CyclicLinkBound.Arrows

namespace CyclicLinkBound.Arrows
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- The incoming nonfavorite targets of a colour form a subsingleton. -/
theorem alternative_unique {F : V → Option V} {c : V → Fin 3} {top : Fin 3 → V}
    (fitsColor : ∀ v w, F v = some w → c w = c v + 1)
    (blocked : ∀ v, F v ≠ some (top (c v + 1)) →
      ∃ z, F (top (c v + 1)) = some z ∧ F z = some v)
    {u v a b : V} (ua : F u = some a) (vb : F v = some b)
    (same : c a = c b) (ha : a ≠ top (c a)) (hb : b ≠ top (c b)) : a = b := by
  have ca := fitsColor _ _ ua
  have cb := fitsColor _ _ vb
  have eq : u = v := unique_exception (fav := fun t => top (c t + 1)) blocked
    (by rw [← ca, ← cb, same])
    (by simpa [ua, ← ca] using ha) (by simpa [vb, ← cb] using hb)
  subst v
  exact Option.some.inj (ua.symm.trans vb)

/-- For each colour, choose its one alternative if it actually receives an arrow. -/
noncomputable def alt (F : V → Option V) (c : V → Fin 3) (top : Fin 3 → V)
    (i : Fin 3) : Option V := by
  classical
  exact if h : ∃ a, c a = i ∧ a ≠ top i ∧ ∃ u, F u = some a then some h.choose else none

omit [DecidableEq V] in
theorem alt_spec {F : V → Option V} {c : V → Fin 3} {top : Fin 3 → V}
    {i a} (h : alt F c top i = some a) : c a = i ∧ a ≠ top i ∧ ∃ u, F u = some a := by
  classical
  unfold alt at h
  split at h
  next pos => cases Option.some.inj h; exact pos.choose_spec
  next => contradiction

omit [DecidableEq V] in
theorem hits_alt {F : V → Option V} {c : V → Fin 3} {top : Fin 3 → V}
    (fitsColor : ∀ v w, F v = some w → c w = c v + 1)
    (blocked : ∀ v, F v ≠ some (top (c v + 1)) →
      ∃ z, F (top (c v + 1)) = some z ∧ F z = some v)
    {a u : V} (hu : F u = some a) (ha : a ≠ top (c a)) :
    alt F c top (c a) = some a := by
  classical
  have pos : ∃ b, c b = c a ∧ b ≠ top (c a) ∧ ∃ v, F v = some b := ⟨a,rfl,ha,u,hu⟩
  obtain ⟨col,ne,v,hv⟩ := pos.choose_spec
  have eq := alternative_unique fitsColor blocked hv hu col (by rwa [col]) ha
  simp [alt, pos, eq]

/-- Every group outside the favorite and alternative has no incoming arrows
and points to the favorite. Its internal contribution can thus be bounded
by treating its vertices as separate singletons. -/
theorem outside_groups {F : V → Option V} {c : V → Fin 3} {top : Fin 3 → V}
    (fitsColor : ∀ v w, F v = some w → c w = c v + 1)
    (blocked : ∀ v, F v ≠ some (top (c v + 1)) →
      ∃ z, F (top (c v + 1)) = some z ∧ F z = some v)
    {a : V} (notTop : a ≠ top (c a)) (notAlt : alt F c top (c a) ≠ some a) :
    (∀ u, F u ≠ some a) ∧ F a = some (top (c a + 1)) := by
  have noIn (u : V) (hu : F u = some a) : False := notAlt (hits_alt fitsColor blocked hu notTop)
  refine ⟨noIn, ?_⟩
  by_contra no
  obtain ⟨z,_,hz⟩ := blocked a no
  exact noIn z hz

def rep (top : Fin 3 → V) (alt : Fin 3 → Option V) (i : Fin 3) : Bool → Option V
  | false => some (top i)
  | true => alt i

def code (F : V → Option V) (top : Fin 3 → V) (alt : Fin 3 → Option V)
    (i : Fin 3) (s : Bool) : Option Bool :=
  match rep top alt i s with
  | none => some false
  | some v => (F v).map (fun u => decide (u ≠ top (i + 1)))

private theorem action_exists (g : Bool → Option Bool)
    (h : g false = some false ∨ g true = some false) :
    ∃ p : Fin 5, ∀ s, action p s = g s := by
  revert g
  decide +kernel

/-- The compressed action of every optimized cyclic assignment is dominated
by one of the four tabulated patterns, up to cyclic rotation. -/
theorem compressed_patterns {F : V → Option V} {c : V → Fin 3} {top : Fin 3 → V}
    (colors : ∀ i, c (top i) = i)
    (fitsColor : ∀ v w, F v = some w → c w = c v + 1)
    (blocked : ∀ v, F v ≠ some (top (c v + 1)) →
      ∃ z, F (top (c v + 1)) = some z ∧ F z = some v)
    (safe : noCycle F) :
    ∃ a b d : Fin 5,
      (∀ i s, action (![a,b,d] i) s = code F top (alt F c top) i s) ∧
      noTriangle (a,b,d) = true ∧
      (patterns.any fun p => dominates p (a,b,d) || dominates (rotate p) (a,b,d) ||
        dominates (rotate (rotate p)) (a,b,d)) = true := by
  classical
  let A := alt F c top
  let R := rep top A
  let D := code F top A
  have color {i s v} (h : R i s = some v) : c v = i := by
    cases s
    · exact Option.some.inj h ▸ colors i
    · exact (alt_spec h).1
  have sameCode {i s v} (h : R i s = some v) :
      D i s = (F v).map (fun u => decide (u ≠ top (i+1))) := by
    simp [D,code,show rep top A i s = some v from h]
  have dummy {i s} (h : R i s = none) : D i s = some false := by
    simp [D,code,show rep top A i s = none from h]
  have favored_real {i s v} (h : R i s = some v) :
      D i s ≠ some false → F v ≠ some (top (c v + 1)) := by
    intro bad good
    apply bad
    rw [color h] at good
    simp [sameCode h,good]
  have localAction (i : Fin 3) : ∃ p : Fin 5, ∀ s, action p s = D i s := by
    apply action_exists
    by_contra! bad
    cases ha : A i with
    | none => exact bad.2 (dummy (s := true) ha)
    | some v =>
      have h0 : R i false = some (top i) := rfl
      have h1 : R i true = some v := ha
      have eq := unique_exception (fav := fun t => top (c t + 1)) blocked
        (by rw [colors i,color h1]) (favored_real h0 bad.1) (favored_real h1 bad.2)
      exact (alt_spec ha).2.1 eq.symm
  choose p hp using localAction
  have step {i s t} (h : D i s = some t) :
      ∃ w, R (i+1) t = some w ∧ ∀ v, R i s = some v → F v = some w := by
    cases hs : R i s with
    | none =>
      have ht := Option.some.inj ((dummy hs).symm.trans h)
      subst t
      exact ⟨top _,rfl,by simp⟩
    | some v =>
      rw [sameCode hs] at h
      obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
      have cw : c w = i+1 := (fitsColor v w hw).trans (by rw [color hs])
      refine ⟨w,?_,by simpa [hs] using hw⟩
      by_cases eq : w = top (i+1)
      · simp [eq, R, rep]
      · have h := hits_alt fitsColor blocked hw (by simpa [cw] using eq)
        rw [cw] at h
        simpa [eq,R,rep,A] using h
  have acyclic : noTriangle (p 0,p 1,p 2) = true := by
    unfold noTriangle
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne]
    have loop (s : Bool) :
        ((action (p 0) s).bind (action (p 1)) |>.bind (action (p 2))) ≠ some s := by
      simp_rw [funext (hp _)]
      intro h
      obtain ⟨b,hb,hd⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a,ha,hab⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨x,hx,fx⟩ := step ha
      obtain ⟨y,hy,fy⟩ := step hab
      obtain ⟨z,hz,fz⟩ := step hd
      exact safe z x y (fx z hz) (fy x hx) (fz y hy)
    exact ⟨loop false,loop true⟩
  refine ⟨p 0,p 1,p 2,?_,acyclic,four_cases _ _ _ acyclic⟩
  intro i s
  fin_cases i <;> apply hp

end CyclicLinkBound.Arrows

namespace CyclicLinkBound

def value (b v : ℤ) : Option Bool → ℤ
  | none => 0
  | some false => b
  | some true => v

def localLoss (i : Fin 5) (a u b v : ℤ) :=
  a * (b - value b v (action i false)) + u * (b - value b v (action i true))

def totalLoss (p : Pattern) (a b c u v w : ℤ) :=
  localLoss p.1 a u b v + localLoss p.2.1 b v c w + localLoss p.2.2 c w a u

def sizes (k a u : ℤ) := 0 ≤ u ∧ u ≤ a ∧ a+u ≤ k

private theorem value_mono {b v : ℤ} (h : 0 ≤ v) (hb : v ≤ b) (x y : Option Bool)
    (le : rank x ≤ rank y) : value b v x ≤ value b v y := by
  cases x with
  | none => cases y with
    | none => rfl
    | some z => cases z <;> simp [value] <;> omega
  | some t => cases t <;> cases y with
    | none => simp [rank] at le
    | some z => cases z <;> simp_all [rank,value]

private theorem local_mono {k a u b v : ℤ} (ha : sizes k a u) (hb : sizes k b v)
    {x y : Fin 5} (le : ∀ s, rank (action x s) ≤ rank (action y s)) :
    localLoss y a u b v ≤ localLoss x a u b v := by
  have h0 := value_mono hb.1 hb.2.1 _ _ (le false)
  have h1 := value_mono hb.1 hb.2.1 _ _ (le true)
  unfold localLoss
  exact add_le_add (mul_le_mul_of_nonneg_left (by omega) (ha.1.trans ha.2.1))
    (mul_le_mul_of_nonneg_left (by omega) ha.1)

def good (p : Pattern) := ∀ (k a b c u v w : ℤ), 2 ≤ k →
  sizes k a u → sizes k b v → sizes k c w →
  0 ≤ gap k a b c u v w (totalLoss p a b c u v w)

private theorem goodness_mono {p q : Pattern} (h : dominates p q = true) (hg : good p) :
    good q := by
  intro k a b c u v w hk ha hb hc
  have order (s : Bool) : rank (action q.1 s) ≤ rank (action p.1 s) ∧
      rank (action q.2.1 s) ≤ rank (action p.2.1 s) ∧ rank (action q.2.2 s) ≤ rank (action p.2.2 s) := by
    have hh := List.all_eq_true.mp h s (by cases s <;> simp)
    exact of_decide_eq_true hh
  have l1 := local_mono ha hb (fun s => (order s).1)
  have l2 := local_mono hb hc (fun s => (order s).2.1)
  have l3 := local_mono hc ha (fun s => (order s).2.2)
  have base := hg k a b c u v w hk ha hb hc
  unfold gap totalLoss at *
  linarith

private theorem good_rotate {p : Pattern} (h : good p) : good (rotate p) := by
  intro k a b c u v w hk ha hb hc
  have base := h k c a b w u v hk hc ha hb
  unfold gap totalLoss rotate at *
  linarith

private theorem listed_good {p : Pattern} (h : p ∈ patterns) : good p := by
  simp [patterns] at h
  rcases h with rfl | rfl | rfl | rfl <;> intro k a b c u v w hk ha hb hc
  all_goals obtain ⟨hu,hua,hau⟩ := ha; obtain ⟨hv,hvb,hbv⟩ := hb; obtain ⟨hw,hwc,hcw⟩ := hc
  all_goals simp [totalLoss,localLoss,action,value]
  · exact case_one ..
  · exact case_two _ _ _ _ _ _ _ hu (by omega)
  · exact case_three _ _ _ _ _ _ _ hu hv hwc (by omega) (by omega) (by omega)
  · exact case_four _ _ _ _ _ _ _ hk hua hvb hwc hau hbv hcw

/-- All triangle-free compressed patterns obey the sharp equal-class bound. -/
theorem pattern_gap {p : Pattern} (h : noTriangle p = true) : good p := by
  have dom := four_cases p.1 p.2.1 p.2.2 h
  obtain ⟨q,hq,comp⟩ := List.any_eq_true.mp dom
  have base := listed_good hq
  simp only [Bool.or_eq_true] at comp
  rcases comp with (h|h)|h
  · exact goodness_mono h base
  · exact goodness_mono h (good_rotate base)
  · exact goodness_mono h (good_rotate (good_rotate base))

end CyclicLinkBound

namespace CyclicLinkBound.Arrows
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def optionalWeight (m : V → ℤ) (v : Option V) := v.elim 0 m

/-- Accounting for the optimized arrow map within one source colour. The
difference from giving every group its favorite target comes entirely from
the two distinguished groups, including a zero-sized absent alternative. -/
theorem color_loss {F : V → Option V} {c : V → Fin 3} {top : Fin 3 → V}
    (colors : ∀ i, c (top i) = i)
    (fitsColor : ∀ v w, F v = some w → c w = c v + 1)
    (blocked : ∀ v, F v ≠ some (top (c v + 1)) →
      ∃ z, F (top (c v + 1)) = some z ∧ F z = some v)
    (m : V → ℤ) (i : Fin 3) (p : Fin 5)
    (enc : ∀ s, action p s = code F top (alt F c top) i s) :
    let A := alt F c top
    let b := m (top (i+1))
    let v := optionalWeight m (A (i+1))
    (∑ x ∈ univ.filter (fun x => c x = i), m x * (b - optionalWeight m (F x))) =
      localLoss p (m (top i)) (optionalWeight m (A i)) b v := by
  classical
  intro A b v
  let S := univ.filter (fun x => c x = i)
  let loss (x : V) := m x * (b - optionalWeight m (F x))
  have ht : top i ∈ S := by simp [S,colors]
  have readWeight {s x} (hx : rep top A i s = some x) (cx : c x = i) :
      value b v (action p s) = optionalWeight m (F x) := by
    rw [enc s]
    unfold code
    change value b v (match rep top A i s with
      | none => some false
      | some u => (F u).map (fun z => decide (z ≠ top (i+1)))) = _
    rw [hx]
    change value b v ((F x).map (fun z => decide (z ≠ top (i+1)))) = optionalWeight m (F x)
    cases h : F x with
    | none => rfl
    | some z =>
      have cz : c z = i+1 := (fitsColor x z h).trans (by rw [cx])
      by_cases eq : z = top (i+1)
      · simp [eq,value,optionalWeight,b]
      · have ha := hits_alt fitsColor blocked h (by simpa [cz] using eq)
        rw [cz] at ha
        simp [eq,value,v,A,ha,optionalWeight]
  have fav := readWeight (s := false) (x := top i) rfl (colors i)
  have outside {x : V} (hx : x ∈ S) (nt : x ≠ top i) (na : A i ≠ some x) : loss x = 0 := by
    have cx := (mem_filter.mp hx).2
    have fx := (outside_groups fitsColor blocked (a := x) (by rwa [cx]) (by rwa [cx])).2
    simp [loss,fx,cx,optionalWeight,b]
  change (∑ x ∈ S, loss x) = _
  rw [← sum_erase_add _ _ ht]
  cases ha : A i with
  | none =>
    have rest : ∑ x ∈ S.erase (top i), loss x = 0 := sum_eq_zero fun x hx =>
      outside (mem_erase.mp hx).2 (mem_erase.mp hx).1 (by simp [ha])
    rw [rest]
    simp [localLoss,optionalWeight,fav,loss]
  | some y =>
    have data := alt_spec ha
    have hy : y ∈ S.erase (top i) := mem_erase.mpr ⟨data.2.1,by simp [S,data.1]⟩
    have other := readWeight (s := true) (x := y) ha data.1
    rw [← sum_erase_add _ _ hy]
    have rest : ∑ x ∈ (S.erase (top i)).erase y, loss x = 0 := by
      apply sum_eq_zero
      intro x hx
      obtain ⟨xy,hx⟩ := mem_erase.mp hx
      exact outside (mem_erase.mp hx).2 (mem_erase.mp hx).1 (by simpa [ha] using xy.symm)
    rw [rest]
    simp [localLoss,optionalWeight,fav,other,loss,add_comm]

def mass (c : V → Fin 3) (m : V → ℤ) (i : Fin 3) :=
  ∑ x ∈ univ.filter (fun x => c x = i), m x

/-- Twice the edges within a colour: all pairs of vertices are joined
except those in the same group. -/
def internal (c : V → Fin 3) (m : V → ℤ) (i : Fin 3) :=
  mass c m i * (mass c m i - 1) - mass c (fun x => m x * (m x - 1)) i

def cross (c : V → Fin 3) (m : V → ℤ) (F : V → Option V) (i : Fin 3) :=
  mass c (fun x => m x * optionalWeight m (F x)) i

private theorem pair_mass {c : V → Fin 3} {top : Fin 3 → V} {F : V → Option V}
    (colors : ∀ i, c (top i) = i) (m : V → ℤ) (hm : ∀ x, 0 ≤ m x) (i : Fin 3) :
    m (top i) + optionalWeight m (alt F c top i) ≤ mass c m i := by
  classical
  let S := univ.filter (fun x => c x = i)
  have ht : top i ∈ S := by simp [S,colors]
  change _ ≤ ∑ x ∈ S, m x
  rw [← sum_erase_add _ _ ht, add_comm]
  apply add_le_add_left
  cases h : alt F c top i with
  | none => exact sum_nonneg fun x _ => hm x
  | some y =>
    obtain ⟨hy,ne,_⟩ := alt_spec h
    exact single_le_sum (fun x _ => hm x) (mem_erase.mpr ⟨ne,by simp [S,hy]⟩)

/-- Sharp bound on the full weighted expression of an optimized arrow
assignment. No singleton assumption on the remaining groups is needed. -/
theorem weighted_link_bound {F : V → Option V} {c : V → Fin 3} {top : Fin 3 → V}
    (colors : ∀ i, c (top i) = i)
    (fitsColor : ∀ v w, F v = some w → c w = c v + 1)
    (blocked : ∀ v, F v ≠ some (top (c v + 1)) →
      ∃ z, F (top (c v + 1)) = some z ∧ F z = some v)
    (safe : noCycle F) (m : V → ℤ) (hm : ∀ x, 0 ≤ m x)
    (heaviest : ∀ x, m x ≤ m (top (c x))) {k : ℤ}
    (equal : ∀ i, mass c m i = k) (hk : 2 ≤ k) :
    (∑ i, (internal c m i + 2 * cross c m F i)) ≤ 5*k^2-k := by
  classical
  obtain ⟨p,q,r,acts,acyclic,_⟩ := compressed_patterns colors fitsColor blocked safe
  let P : Fin 3 → Fin 5 := ![p,q,r]
  let a (i : Fin 3) := m (top i)
  let u (i : Fin 3) := optionalWeight m (alt F c top i)
  have sizes' (i : Fin 3) : sizes k (a i) (u i) := by
    refine ⟨?_,?_,(pair_mass (F := F) colors m hm i).trans_eq (equal i)⟩
    · unfold u
      cases alt F c top i with
      | none => rfl
      | some y => exact hm y
    · unfold u
      cases h : alt F c top i with
      | none => exact hm _
      | some y => simpa [optionalWeight,a,(alt_spec h).1] using heaviest y
  have inside (i : Fin 3) : internal c m i ≤
      k*(k-1) - (a i*(a i-1) + u i*(u i-1)) := by
    let f (x : V) := m x*(m x-1)
    have nonneg (x : V) : 0 ≤ f x := by
      by_cases h : m x = 0
      · simp [f,h]
      · exact mul_nonneg (hm x) (by have := hm x; omega)
    have h := pair_mass (F := F) colors f nonneg i
    have val : optionalWeight f (alt F c top i) = u i*(u i-1) := by
      unfold u
      cases alt F c top i <;> simp [optionalWeight,f]
    rw [val] at h
    unfold internal
    rw [equal]
    exact sub_le_sub_left h _
  have across (i : Fin 3) : cross c m F i =
      k*a (i+1) - localLoss (P i) (a i) (u i) (a (i+1)) (u (i+1)) := by
    have h := color_loss colors fitsColor blocked m i (P i) (acts i)
    change (∑ x ∈ univ.filter (fun x => c x = i),
      m x*(a (i+1)-optionalWeight m (F x))) = _ at h
    simp_rw [mul_sub] at h
    rw [sum_sub_distrib, ← sum_mul] at h
    change mass c m i * a (i+1) - cross c m F i = _ at h
    rw [equal] at h
    change k * a (i+1) - cross c m F i = localLoss (P i) (a i) (u i) (a (i+1)) (u (i+1)) at h
    linarith
  have bound := pattern_gap acyclic k (a 0) (a 1) (a 2) (u 0) (u 1) (u 2)
    hk (sizes' 0) (sizes' 1) (sizes' 2)
  have h0 := inside 0
  have h1 := inside 1
  have h2 := inside 2
  rw [Fin.sum_univ_three]
  simp_rw [across]
  unfold gap totalLoss at bound
  change _ + 2*(k*a 1 - localLoss p (a 0) (u 0) (a 1) (u 1)) +
    (_ + 2*(k*a 2 - localLoss q (a 1) (u 1) (a 2) (u 2))) +
    (_ + 2*(k*a 0 - localLoss r (a 2) (u 2) (a 0) (u 0))) ≤ _
  linarith

omit [DecidableEq V] in
private theorem score_eq (c : V → Fin 3) (w : V → ℕ) (F : V → Option V) :
    ∑ i, cross c (fun x => (w x : ℤ)) F i = (score w F : ℤ) := by
  classical
  unfold cross mass
  rw [sum_fiberwise_eq_sum_filter]
  simp only [mem_univ, filter_true, score, Nat.cast_sum, Nat.cast_mul]
  apply sum_congr rfl
  intro x _
  cases F x <;> simp [optionalWeight]

/-- The sharp weighted bound for every triangle-free cyclic partial assignment,
with any number of groups and no optimality assumption on its arrows. -/
theorem all_assignments {J : V → Option V} {c : V → Fin 3} {top : Fin 3 → V}
    (colors : ∀ i, c (top i) = i)
    (fitsColor : ∀ v z, J v = some z → c z = c v + 1)
    (safe : noCycle J) (w : V → ℕ) (heaviest : ∀ x, w x ≤ w (top (c x)))
    {k : ℤ} (equal : ∀ i, mass c (fun x => (w x : ℤ)) i = k) (hk : 2 ≤ k) :
    let m (x : V) := (w x : ℤ)
    (∑ i, (internal c m i + 2 * cross c m J i)) ≤ 5*k^2-k := by
  classical
  intro m
  have distinct (s : V) : top (c s+1) ≠ s := by
    intro eq
    have h := colors (c s+1)
    rw [eq] at h
    generalize c s = i at h
    fin_cases i <;> contradiction
  obtain ⟨F,hf,hc,best,blocked⟩ := optimal_favorites
    (fun s z => c z = c s+1) w (fun s => top (c s+1))
    (fun s => colors _) distinct (fun s t h => by simpa [← h] using heaviest t)
  have bound := weighted_link_bound colors hf blocked hc m
    (fun x => Int.natCast_nonneg _) (fun x => by dsimp [m]; exact_mod_cast heaviest x) equal hk
  have cmp : (score w J : ℤ) ≤ (score w F : ℤ) := by exact_mod_cast best J fitsColor safe
  rw [sum_add_distrib, ← mul_sum, score_eq] at bound ⊢
  linarith

end CyclicLinkBound.Arrows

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

end CyclicLinkBound.Arrows

namespace CyclicLinkBound
open Finset
variable {T P : Type*} [DecidableEq T] [DecidableEq P]

/-- Every missing old obstruction costs at most one deletion in the link.
For triple systems, faces t is the set of three pairs in the old triple t. -/
theorem repair_link (old kept : Finset T) (faces : T → Finset P) (link : Finset P)
    (nonempty : ∀ t∈old, (faces t).Nonempty)
    (compatible : ∀ t∈kept, ¬faces t ⊆ link) :
    ∃ repaired ⊆ link, (∀ t∈old, ¬faces t ⊆ repaired) ∧
      link.card ≤ repaired.card + (old \ kept).card := by
  classical
  let active := old.filter (fun t => faces t ⊆ link)
  have inside : active ⊆ old \ kept := by
    intro t ht
    obtain ⟨ho,full⟩ := mem_filter.mp ht
    exact mem_sdiff.mpr ⟨ho,fun hk => compatible t hk full⟩
  let pick (t : active) : P := (nonempty t (mem_filter.mp t.prop).1).choose
  have picked (t : active) : pick t ∈ faces t := Exists.choose_spec (nonempty t (mem_filter.mp t.prop).1)
  let cuts := active.attach.image pick
  have cost : cuts.card ≤ (old \ kept).card := by
    calc
      _ ≤ active.attach.card := card_image_le
      _ = active.card := card_attach
      _ ≤ _ := card_le_card inside
  have inlink : cuts ⊆ link := by
    intro p hp
    obtain ⟨t,_,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp t.prop).2 (picked t)
  refine ⟨link \ cuts,sdiff_subset,?_,?_⟩
  · intro t ht full
    have member : t∈active := mem_filter.mpr ⟨ht,full.trans sdiff_subset⟩
    let e : active := ⟨t,member⟩
    have hc : pick e ∈ cuts := mem_image_of_mem _ (mem_attach _ _)
    exact (mem_sdiff.mp (full (picked e))).2 hc
  · have eq := card_sdiff_of_subset inlink
    have le := card_le_card inlink
    omega

end CyclicLinkBound

namespace CyclicLinkBound
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

def cyclicTriple (c : V → Fin 3) (t : Finset V) :=
  (∀ i, (t.filter (fun v => c v = i)).card=1) ∨
  ∃ i, (t.filter (fun v => c v = i)).card=2 ∧ (t.filter (fun v => c v = i+1)).card=1

noncomputable def oldCore (c : V → Fin 3) (x : V) : Finset (Finset V) := by
  classical exact ((univ.erase x).powersetCard 3).filter (cyclicTriple c)

private def pairGraph (P : Finset (Finset V)) : SimpleGraph V where
  Adj a b := a ≠ b ∧ {a,b} ∈ P
  symm := ⟨fun a b h => ⟨h.1.symm, by simpa [pair_comm] using h.2⟩⟩

private theorem edge_count (P : Finset (Finset V)) (two : ∀ p ∈ P, p.card=2) :
    let G := pairGraph P
    haveI : DecidableRel G.Adj := Classical.decRel _
    G.edgeFinset.card = P.card := by
  classical
  apply card_bij (fun e _ => e.toFinset)
  · rintro ⟨a,b⟩ he
    have h : (pairGraph P).Adj a b := by simpa using he
    simpa [Sym2.toFinset_mk_eq] using h.2
  · intro e _ f _ eq
    ext z
    simpa using (Iff.of_eq (congrArg (fun t : Finset V => z ∈ t) eq))
  · intro p hp
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp (two _ hp)
    exact ⟨s(a,b),by simpa using (show (pairGraph P).Adj a b from ⟨ne,hp⟩),Sym2.toFinset_mk_eq⟩

private theorem pattern_of_order {c : V → Fin 3} {a b d : V}
    (ab : a ≠ b) (bd : b ≠ d) (da : d ≠ a)
    (pat : forbiddenLink (c a) (c b) (c d)) : cyclicTriple c {a,b,d} := by
  classical
  have eval (i : Fin 3) : (({a,b,d} : Finset V).filter (fun x => c x = i)).card =
      (if c a = i then 1 else 0) + (if c b = i then 1 else 0) + (if c d = i then 1 else 0) := by
    by_cases ha : c a = i <;> by_cases hb : c b = i <;> by_cases hd : c d = i <;>
      simp [Finset.filter_insert,Finset.filter_singleton,ha,hb,hd,ab,bd,Ne.symm da]
  unfold cyclicTriple
  simp_rw [eval]
  revert pat
  generalize c a = u, c b = v, c d = w
  unfold forbiddenLink
  revert u v w
  decide +kernel

/-- Add edges from the deleted vertex to the entire successor class.
Every triangle on the new vertex has an allowed color pattern. -/
theorem deficient_link {k : ℕ} (hk : 2 ≤ k) (c : V → Fin 3)
    (bal : ∀ i, (univ.filter (fun v => c v=i)).card=k) (x : V) (L : Finset (Finset V))
    (pairs : L ⊆ (univ.erase x).powersetCard 2)
    (valid : ∀ t ∈ oldCore c x, ¬ t.powersetCard 2 ⊆ L) :
    2*(L.card : ℤ) ≤ 5*(k : ℤ)^2-3*k := by
  classical
  let S := univ.filter (fun v => c v = c x+1)
  let star := S.image (fun v => ({x,v} : Finset V))
  have different (i : Fin 3) : i ≠ i+1 := by fin_cases i <;> decide
  have nx {v} (hv : v ∈ S) : x ≠ v := by
    rintro rfl
    exact different _ (mem_filter.mp hv).2
  have injective : Set.InjOn (fun v => ({x,v} : Finset V)) (S : Set V) := by
    intro a ha b hb eq
    change ({x,a} : Finset V) = {x,b} at eq
    have has : a ∈ ({x,b} : Finset V) := eq ▸ (by simp : a ∈ ({x,a} : Finset V))
    simpa [(nx ha).symm] using has
  have cardStar : star.card = k := (card_image_of_injOn injective).trans (bal _)
  have old {p} (hp : p ∈ L) : x ∉ p := fun hx =>
    (notMem_erase x univ) ((mem_powersetCard.mp (pairs hp)).1 hx)
  have disj : Disjoint L star := disjoint_left.mpr (by
    intro p hp hs
    obtain ⟨v,_,rfl⟩ := mem_image.mp hs
    exact old hp (by simp))
  let P := L ∪ star
  let G := pairGraph P
  let _ : DecidableRel G.Adj := Classical.decRel _
  have cardP : P.card=L.card+k := by rw [show P = L ∪ star from rfl,card_union_of_disjoint disj,cardStar]
  have allTwo (p) (hp : p ∈ P) : p.card = 2 := by
    rcases mem_union.mp hp with hl|hs
    · exact (mem_powersetCard.mp (pairs hl)).2
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
      simp [nx hv]
  have new_adj {v} (h : G.Adj x v) : c v = c x+1 := by
    rcases mem_union.mp h.2 with hl|hs
    · exact (old hl (by simp)).elim
    · obtain ⟨z,hz,eq⟩ := mem_image.mp hs
      have hv : v ∈ ({x,z} : Finset V) := eq.symm ▸ (by simp : v ∈ ({x,v} : Finset V))
      have vz : v=z := by simpa [h.1.symm] using hv
      exact vz ▸ (mem_filter.mp hz).2
  have old_adj {a b} (h : G.Adj a b) (ha : a ≠ x) (hb : b ≠ x) : {a,b} ∈ L := by
    rcases mem_union.mp h.2 with hl|hs
    · exact hl
    obtain ⟨v,_,eq⟩ := mem_image.mp hs
    have hx : x ∈ ({a,b} : Finset V) := eq ▸ (by simp : x ∈ ({x,v} : Finset V))
    simp [Ne.symm ha,Ne.symm hb] at hx
  have okNew (i : Fin 3) : ¬ forbiddenLink i (i+1) (i+1) ∧
      ¬ forbiddenLink (i+1) i (i+1) ∧ ¬ forbiddenLink (i+1) (i+1) i := by
    unfold forbiddenLink; revert i; decide +kernel
  have ok : Avoids G c forbiddenLink := by
    intro a b d ab bd da pat
    by_cases ax : a=x
    · subst a; rw [new_adj ab,new_adj da.symm] at pat; exact (okNew _).1 pat
    by_cases bx : b=x
    · subst b; rw [new_adj ab.symm,new_adj bd] at pat; exact (okNew _).2.1 pat
    by_cases dx : d=x
    · subst d; rw [new_adj da,new_adj bd.symm] at pat; exact (okNew _).2.2 pat
    let t : Finset V := {a,b,d}
    have tr : t ∈ oldCore c x := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,pattern_of_order ab.1 bd.1 da.1 pat⟩
      · simp [t,insert_subset_iff,ax,bx,dx]
      · simp [t,ab.1,bd.1,da.1.symm]
    apply valid t tr
    intro p hp
    have sub := (mem_powersetCard.mp hp).1
    obtain ⟨v,w,vw,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
    simp only [t,insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton] at sub
    rcases sub with ⟨(rfl|rfl|rfl),(rfl|rfl|rfl)⟩ <;>
      first | contradiction | exact old_adj ab ax bx | exact old_adj ab.symm bx ax |
        exact old_adj bd bx dx | exact old_adj bd.symm dx bx |
        exact old_adj da dx ax | exact old_adj da.symm ax dx
  have bound := Arrows.balanced_graph_bound G c ok hk bal
  have num := edge_count P allTwo
  change G.edgeFinset.card=P.card at num
  rw [num,cardP,Nat.cast_add] at bound
  linarith

end CyclicLinkBound

namespace CyclicLinkBound.CoreCount
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]
instance (c : V → Fin 3) (t : Finset V) : Decidable (cyclicTriple c t) := by
  unfold cyclicTriple
  infer_instance
def profile (c : V → Fin 3) (t : Finset (V)) (i : Fin 3) := t.filter (fun v => c v=i)
def box (S : Finset V) (c : V → Fin 3) (k : Fin 3 → ℕ) :=
  Fintype.piFinset (fun i => (profile c S i).powersetCard (k i))
def counts (i j : Fin 3) : ℕ := if j=i then 2 else if j=i+1 then 1 else 0
def choices (S : Finset V) (c : V → Fin 3) :=
  box S c (fun _ => 1) ∪ univ.biUnion (fun i => box S c (counts i))

private theorem partition_size (c : V → Fin 3) (t : Finset (V)) :
    ∑ i : Fin 3, (profile c t i).card = t.card :=
  (card_eq_sum_card_fiberwise (f:=c) (t:=univ) (fun _ _ => mem_univ _)).symm

private theorem complete_counts (v : Fin 3 → ℕ) (i : Fin 3) (h : ∑ j, v j = 3)
    (two : v i=2) (one : v (i+1)=1) : ∀ j, v j=counts i j := by
  rw [Fin.sum_univ_three] at h
  intro j
  fin_cases i <;> fin_cases j <;> simp [counts] at * <;> omega

theorem card_profile_bound (S : Finset V) (c : V → Fin 3) :
    let s := fun i => (profile c S i).card
    (S.powersetCard 3 |>.filter (cyclicTriple c)).card ≤ s 0*s 1*s 2 +
      (s 0).choose 2*s 1 + (s 1).choose 2*s 2 + (s 2).choose 2*s 0 := by
  dsimp only
  have inj : Function.Injective (profile c) := by
    intro t u eq; ext x
    have a := congrArg (fun f : Fin 3 → Finset (V) => x ∈ f (c x)) eq
    simpa [profile] using a
  have subset : (S.powersetCard 3 |>.filter (cyclicTriple c)).image (profile c) ⊆ choices S c := by
    intro f hf
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hf
    obtain ⟨tr,pat⟩ := mem_filter.mp ht
    have inBox {k : Fin 3 → ℕ} (h : ∀ i, (profile c t i).card = k i) : profile c t ∈ box S c k :=
      Fintype.mem_piFinset.mpr (fun i => mem_powersetCard.mpr ⟨filter_subset_filter _ (mem_powersetCard.mp tr).1,h i⟩)
    rcases pat with all | ⟨i,two,one⟩
    · exact mem_union_left _ (inBox all)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,inBox (complete_counts _ i
          ((partition_size c t).trans (mem_powersetCard.mp tr).2) two one)⟩)
  have h := (card_le_card subset).trans (card_union_le ..)
  rw [card_image_of_injective _ inj] at h
  have total := h.trans (Nat.add_le_add_left card_biUnion_le _)
  simpa [box,counts,Fintype.card_piFinset,Fin.prod_univ_three,Fin.sum_univ_three,
    Nat.add_assoc,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using total

theorem double_choose (a : ℕ) : 2*(a.choose 2 : ℤ)=(a:ℤ)*(a-1) := by
  cases a with
  | zero => decide
  | succ a =>
    have h := Nat.choose_succ_right_eq (a+1) 1
    simp only [Nat.choose_one_right,Nat.add_sub_cancel] at h
    have hh : (2:ℤ)*((a+1).choose 2 : ℤ) = ((a+1 : ℕ):ℤ)*(a:ℤ) := by
      exact_mod_cast (by rw [mul_comm]; exact h : 2*(a+1).choose 2 = (a+1)*a)
    push_cast at hh ⊢
    linarith


theorem old_size {k : ℕ} (hk : 2 ≤ k) (c : V → Fin 3)
    (bal : ∀ i, (univ.filter (fun v => c v=i)).card=k) (x : V) :
    2*((oldCore c x).card : ℤ) ≤ (k:ℤ)^2*(5*k-3) - (5*(k:ℤ)^2-3*k) := by
  classical
  let s (i : Fin 3) := (profile c (univ.erase x) i).card
  have bound : (oldCore c x).card ≤ s 0*s 1*s 2 + (s 0).choose 2*s 1 + (s 1).choose 2*s 2 +
    (s 2).choose 2*s 0 := by
    convert! card_profile_bound (univ.erase x) c using 1
    congr! 4
    ext t
    simp [oldCore]
  have count (i : Fin 3) : (s i : ℤ) = if c x=i then (k:ℤ)-1 else k := by
    unfold s profile
    rw [filter_erase]
    by_cases h : c x=i
    · rw [card_erase_of_mem (by simp [h]),bal]
      simp [h, Nat.cast_sub (by omega : 1 ≤ k)]
    · rw [erase_eq_of_notMem (by simp [h]),bal]
      simp [h]
  have scaled : 2*((oldCore c x).card : ℤ) ≤
      2*(s 0:ℤ)*s 1*s 2 + (s 0:ℤ)*(s 0-1)*s 1 +
      (s 1:ℤ)*(s 1-1)*s 2 + (s 2:ℤ)*(s 2-1)*s 0 := by
    have h : ((oldCore c x).card : ℤ) ≤
        (s 0:ℤ)*s 1*s 2 + ((s 0).choose 2:ℤ)*s 1 + ((s 1).choose 2:ℤ)*s 2 +
        ((s 2).choose 2:ℤ)*s 0 := by exact_mod_cast bound
    linarith only [h, congrArg (· * (s 1:ℤ)) (double_choose (s 0)),
      congrArg (· * (s 2:ℤ)) (double_choose (s 1)),
      congrArg (· * (s 0:ℤ)) (double_choose (s 2))]
  simp_rw [count] at scaled
  generalize c x = i at scaled
  fin_cases i <;> simp +decide at scaled <;> linarith

end CyclicLinkBound.CoreCount

namespace CyclicLinkBound
open Finset

/-- One-vertex edits, allowing arbitrary deletions of cyclic core triples.
The objective counts every retainable old triple and each selected link pair. -/
theorem single_vertex_bound (k : ℕ) (c : Fin (3*k) → Fin 3)
    (bal : ∀ i, (univ.filter (fun v => c v=i)).card=k) (x : Fin (3*k))
    (L : Finset (Finset (Fin (3*k)))) (pairs : L ⊆ (univ.erase x).powersetCard 2) :
    2*((((univ.erase x).powersetCard 3).filter (fun t =>
      cyclicTriple c t ∧ ¬t.powersetCard 2 ⊆ L)).card + L.card) ≤ k^2*(5*k-3) := by
  classical
  let O := oldCore c x
  let K := ((univ.erase x).powersetCard 3).filter (fun t =>
      cyclicTriple c t ∧ ¬t.powersetCard 2 ⊆ L)
  change 2*(K.card+L.card) ≤ _
  have small (hk : k ≤ 1) : 2*(K.card+L.card) ≤ k^2*(5*k-3) := by
    have one : k=1 := by have := x.isLt; omega
    subst k
    have old : (univ.erase x).card = 2 := by simp
    have ka : K.card ≤ ((univ.erase x).powersetCard 3).card := card_le_card (filter_subset ..)
    have la := card_le_card pairs
    rw [card_powersetCard,old] at ka la
    change K.card ≤ 0 at ka
    change L.card ≤ 1 at la
    change 2*(K.card+L.card) ≤ 2
    omega
  by_cases hk : 2 ≤ k
  · have sub : K ⊆ O := by
      intro t ht
      simpa [O,oldCore] using And.intro (mem_powersetCard.mp (mem_filter.mp ht).1) (mem_filter.mp ht).2.1
    have nonempty (t) (ht : t∈O) : (t.powersetCard 2).Nonempty := by
      have h : t.card = 3 := by
        simp [O,oldCore] at ht
        exact ht.1.2
      exact powersetCard_nonempty.mpr (by omega)
    obtain ⟨R,rl,valid,cost⟩ := repair_link O K (fun t => t.powersetCard 2) L nonempty
      (fun t ht => (mem_filter.mp ht).2.2)
    have link := deficient_link hk c bal x R (rl.trans pairs) valid
    have count := CoreCount.old_size hk c bal x
    have part := card_sdiff_add_card_eq_card sub
    have paid : K.card + L.card ≤ O.card + R.card := by omega
    have paidZ : (K.card:ℤ) + L.card ≤ (O.card:ℤ) + R.card := by exact_mod_cast paid
    change 2*(O.card:ℤ) ≤ _ at count
    zify [show 3 ≤ 5*k by omega]
    linarith
  · exact small (by omega)

end CyclicLinkBound

theorem OMA.solution : OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1.H1 := by
  intro k c bal x L pairs
  convert! CyclicLinkBound.single_vertex_bound k c bal x L pairs using 1

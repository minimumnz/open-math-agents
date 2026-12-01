import QuotientArrows
import DeletedTriples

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

#print axioms deficient_link
end CyclicLinkBound

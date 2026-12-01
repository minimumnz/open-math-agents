import BalancedConstruction

namespace Tetrahedron.Construction
open Finset

/-- Witnesses for an added triple q. An index x is outside q and the
corresponding deleted triple is contained in q with x adjoined. -/
private theorem witness_set {k : ℕ} (c : Fin (3*k) → Fin 3)
    (bal : ∀ i, (profile c univ i).card=k) {F : Finset (Finset (Fin (3*k)))}
    (valid : Valid univ F) {t : Finset (Fin (3*k))} (ht : t∈F \ cyclicFamily c) :
    ∃ W ⊆ cyclicFamily c \ F, W.card = k ∧
      (∀ q∈W, 2 ≤ (q∩t).card) ∧
      ∀ s : Finset (Fin (3*k)), s.card=3 → (t∩s).card≤1 →
        (W.filter (fun q => 2 ≤ (q∩s).card)).card ≤ 2*(t∩s).card := by
  classical
  obtain ⟨i,f,inj,props⟩ := distinct_deletion_witnesses c valid (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2
  let P := profile c univ i
  let W := (univ : Finset P).image f
  refine ⟨W,?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp (props x).1).1
  · rw [show W = univ.image f from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact bal i
  · intro q hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hq
    obtain ⟨p,hp⟩ := (mem_filter.mp (props x).1).2
    obtain ⟨hq,pt⟩ := mem_filter.mp hp
    obtain ⟨pq,ps⟩ := mem_powersetCard.mp hq
    exact ps ▸ card_le_card (subset_inter pq pt)
  · intro s ss sep
    let J := (univ : Finset P).filter (fun x => 2 ≤ (f x ∩ s).card)
    have index {x : P} (hx : x∈J) : x.val∈s \ t ∧ (t∩s).Nonempty := by
      let p := f x ∩ s
      have big : 2 ≤ p.card := (mem_filter.mp hx).2
      have sub : p ⊆ insert x.val t := inter_subset_left.trans (props x).2.2.1
      have memx : x.val∈p := by
        by_contra no
        have incl : p ⊆ t∩s := fun a ha => mem_inter.mpr
          ⟨(mem_insert.mp (sub ha)).resolve_left (fun eq => no (eq ▸ ha)),(mem_inter.mp ha).2⟩
        have := card_le_card incl
        omega
      have remain := card_erase_of_mem memx
      obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (p.erase x.val).card)
      have ap := mem_of_mem_erase ha
      exact ⟨mem_sdiff.mpr ⟨(mem_inter.mp memx).2,(props x).2.2.2⟩,a,mem_inter.mpr
        ⟨(mem_insert.mp (sub ap)).resolve_left (ne_of_mem_erase ha),(mem_inter.mp ap).2⟩⟩
    have bound : J.card ≤ 2*(t∩s).card := by
      by_cases empty : J.Nonempty
      · obtain ⟨x,hx⟩ := empty
        have pos := card_pos.mpr (index hx).2
        have dst : J.image Subtype.val ⊆ s \ t := by
          intro v hv
          obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
          exact (index hy).1
        have size := card_le_card dst
        rw [card_image_of_injective _ Subtype.val_injective] at size
        have ar := card_sdiff_add_card_inter s t
        rw [inter_comm s t] at ar
        omega
      · rw [not_nonempty_iff_eq_empty.mp empty]; simp
    have sub : W.filter (fun q => 2 ≤ (q∩s).card) ⊆ J.image f := by
      intro q hq
      obtain ⟨hw,hs⟩ := mem_filter.mp hq
      obtain ⟨x,_,rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans bound)

def collisions {T V : Type*} [DecidableEq T] [DecidableEq V] (tags : T → Finset V) (t s : T) :=
  if t = s then 0 else (tags t ∩ tags s).card

def penalty {T V : Type*} [DecidableEq T] [DecidableEq V] (tags : T → Finset V) (B : Finset T) :=
  ∑ t ∈ B, ∑ s ∈ B, collisions tags t s

private theorem penalty_insert {T V : Type*} [DecidableEq T] [DecidableEq V] (tags : T → Finset V)
    (B : Finset T) {t : T} (ht : t ∉ B) :
    penalty tags (insert t B) = penalty tags B + 2*∑ s∈B, collisions tags t s := by
  classical
  have flip (a b : T) : collisions tags a b = collisions tags b a := by
    simp [collisions,eq_comm,inter_comm]
  simp only [penalty,sum_insert ht,sum_add_distrib]
  rw [sum_congr rfl (fun s (_ : s ∈ B) => flip s t)]
  simp [collisions,two_mul,add_comm,add_left_comm,add_assoc]
  rfl

/-- Each unordered pair of selected additions intersecting in one vertex can
save at most two deletions. Vertex-disjoint pairs save none. -/
theorem packing_with_overlaps {k : ℕ} (c : Fin (3*k) → Fin 3)
    (bal : ∀ i, (profile c univ i).card=k) {F : Finset (Finset (Fin (3*k)))}
    (valid : Valid univ F) (A : Finset (Finset (Fin (3*k))))
    (added : A ⊆ F \ cyclicFamily c)
    (overlaps : ∀ t∈A, ∀ s∈A, t ≠ s → (t∩s).card ≤ 1) :
    A.card*k ≤ (cyclicFamily c \ F).card + penalty id A := by
  classical
  let D := cyclicFamily c \ F
  choose W inside size near limit using fun t : A => witness_set c bal valid (added t.property)
  have prove (B : Finset A) : B.card*k ≤ (B.biUnion W).card + penalty Subtype.val B := by
    induction B using Finset.induction_on with
    | empty => simp [penalty]
    | @insert t B notin ih =>
      have ic (s : A) (hs : s∈B) : (W t∩W s).card ≤ 2*collisions Subtype.val t s := by
        have ne : t.val ≠ s.val := fun eq => notin (Subtype.ext eq ▸ hs)
        have ov := overlaps t t.prop s s.prop ne
        rw [collisions, if_neg (fun e => ne (congrArg Subtype.val e))]
        have inc : W t ∩ W s ⊆ (W t).filter (fun q => 2 ≤ (q∩s.val).card) := by
          intro q hq
          obtain ⟨qt,qs⟩ := mem_inter.mp hq
          exact mem_filter.mpr ⟨qt,near s q qs⟩
        exact (card_le_card inc).trans (limit t s.val (valid.1 _ (mem_sdiff.mp (added s.prop)).1).2
          ov)
      have sub : W t ∩ B.biUnion W ⊆ B.biUnion (fun s => W t ∩ W s) := by
        intro q hq
        obtain ⟨ht,hs⟩ := mem_inter.mp hq
        obtain ⟨s,hb',hw⟩ := mem_biUnion.mp hs
        exact mem_biUnion.mpr ⟨s,hb',mem_inter.mpr ⟨ht,hw⟩⟩
      have lost : (W t ∩ B.biUnion W).card ≤ 2*∑ s ∈ B, collisions Subtype.val t s := by
        rw [mul_sum]
        exact ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum ic)
      have total := card_union_add_card_inter (W t) (B.biUnion W)
      rw [size t] at total
      rw [card_insert_of_notMem notin,biUnion_insert,penalty_insert _ _ notin,add_mul]
      omega
  have result := prove univ
  have sub : univ.biUnion W ⊆ D := by
    intro q hq
    obtain ⟨t,_,hw⟩ := mem_biUnion.mp hq
    exact inside t hw
  simp only [card_univ,Fintype.card_coe] at result
  have same : penalty (Subtype.val : A → _) univ = penalty id A := by
    unfold penalty collisions
    change (∑ t ∈ A.attach, ∑ u ∈ A.attach, _) = _
    simp only [Subtype.ext_iff, id_eq]
    let charge (a b : Finset (Fin (3*k))) := if a=b then 0 else (a∩b).card
    calc
      _ = ∑ a∈A.attach, ∑ b∈A, charge a.val b := by
        apply sum_congr rfl
        intro a _
        exact sum_attach A (charge a.val)
      _ = _ := sum_attach A (fun a => ∑ b∈A, charge a b)
  rw [same] at result
  exact result.trans (Nat.add_le_add_right (card_le_card sub) _)

/-- For any linear subfamily of m additions, at least mk−m(m−1)
canonical triples are missing. Disjoint additions cost a full k apiece. -/
theorem packing_bound {k : ℕ} (c : Fin (3*k) → Fin 3)
    (bal : ∀ i, (profile c univ i).card=k) {F : Finset (Finset (Fin (3*k)))}
    (valid : Valid univ F) (A : Finset (Finset (Fin (3*k))))
    (added : A ⊆ F \ cyclicFamily c) (b : ℕ) (hb : b ≤ 1)
    (overlaps : ∀ t∈A, ∀ s∈A, t ≠ s → (t∩s).card ≤ b) :
    A.card*k ≤ (cyclicFamily c \ F).card + b*A.card*(A.card-1) := by
  have rule := packing_with_overlaps c bal valid A added (fun t ht s hs ne => (overlaps t ht s hs ne).trans hb)
  have each (t) (ht : t∈A) : ∑ s∈A, collisions id t s ≤ (A.card-1)*b := by
    rw [← sum_erase_add _ _ ht]
    have lim : ∑ s∈A.erase t, collisions id t s ≤ ∑ _ ∈ A.erase t, b := by
      apply sum_le_sum
      intro s hs
      have ne := (mem_erase.mp hs).1
      simpa [collisions,Ne.symm ne] using overlaps t ht s (mem_of_mem_erase hs) (Ne.symm ne)
    simpa [collisions,card_erase_of_mem ht] using lim
  have lim := sum_le_sum each
  simp only [sum_const,nsmul_eq_mul] at lim
  unfold penalty at rule
  apply rule.trans (Nat.add_le_add_left ?_ _)
  simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using lim

#print axioms packing_with_overlaps
#print axioms packing_bound
end Tetrahedron.Construction

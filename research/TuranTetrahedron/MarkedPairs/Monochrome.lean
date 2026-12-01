import Mathlib

namespace Tetrahedron.Monochrome
open Finset
variable {V : Type*} [DecidableEq V]

/-- Given a monochromatic triple and an external vertex, at least one pair
of the triple must be missing from the external link. A missing pair can
cover at most |A|−2 triples of the original class A. -/
theorem link_cover (A G : Finset (Finset V)) (S : Finset V)
    (triples : G ⊆ S.powersetCard 3)
    (cover : ∀ t∈G, ∃ p∈A, p∈t.powersetCard 2) :
    G.card ≤ A.card*(S.card-2) := by
  classical
  let extensions (p : Finset V) := (S \ p).image (fun x => insert x p)
  let pairs := A.filter (fun p => p ⊆ S ∧ p.card=2)
  have sub : G ⊆ pairs.biUnion extensions := by
    intro t ht
    obtain ⟨ts,size⟩ := mem_powersetCard.mp (triples ht)
    obtain ⟨p,hp,pair⟩ := cover t ht
    obtain ⟨pt,ps⟩ := mem_powersetCard.mp pair
    have diff : (t \ p).card=1 := by rw [card_sdiff_of_subset pt,size,ps]
    obtain ⟨x,hx⟩ := card_eq_one.mp diff
    have xt : x∈t \ p := by simp [hx]
    have eq : insert x p=t := by
      ext a
      constructor
      · intro ha
        exact (mem_insert.mp ha).elim (fun e => e ▸ (mem_sdiff.mp xt).1) (fun h => pt h)
      · intro ha
        by_cases ap : a∈p
        · exact mem_insert_of_mem ap
        · have mem : a∈t \ p := mem_sdiff.mpr ⟨ha,ap⟩
          exact mem_insert.mpr (Or.inl (by simpa [hx] using mem))
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,pt.trans ts,ps⟩,mem_image.mpr
      ⟨x,mem_sdiff.mpr ⟨ts (mem_sdiff.mp xt).1,(mem_sdiff.mp xt).2⟩,eq⟩⟩
  have bound (p) (hp : p∈pairs) : (extensions p).card ≤ S.card-2 := by
    obtain ⟨_,ps,sz⟩ := mem_filter.mp hp
    exact (card_image_le.trans_eq (card_sdiff_of_subset ps)).trans_eq (by rw [sz])
  calc
    _ ≤ _ := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ pairs, (S.card-2) := sum_le_sum bound
    _ = pairs.card*(S.card-2) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (filter_subset ..))

/-- On distinct classes S and T, compare monochrome additions in S with
missing forward triples containing a pair from S and one vertex from T. -/
theorem forward_deficit (H : Finset (Finset V)) (S T : Finset V) (disj : Disjoint S T)
    (free : ∀ K : Finset V, K.card=4 → ¬ K.powersetCard 3 ⊆ H) :
    let G := (S.powersetCard 3).filter (·∈H)
    let D := T.biUnion (fun y => ((S.powersetCard 2).filter (fun p => insert y p ∉ H)).image (insert y))
    T.card*G.card ≤ D.card*(S.card-2) := by
  classical
  intro G D
  let missing (y : V) := (S.powersetCard 2).filter (fun p => insert y p ∉ H)
  have cover (y) (hy : y∈T) : G.card ≤ (missing y).card*(S.card-2) := by
    apply link_cover (missing y) G S (filter_subset ..)
    intro t ht
    obtain ⟨old,present⟩ := mem_filter.mp ht
    obtain ⟨ts,size⟩ := mem_powersetCard.mp old
    have yt : y∉t := fun mem => disjoint_left.mp disj (ts mem) hy
    obtain ⟨q,hq,absent⟩ := not_subset.mp (free (insert y t) (by simp [yt,size]))
    obtain ⟨sub,qs⟩ := mem_powersetCard.mp hq
    have yq : y∈q := by
      by_contra no
      have inc : q⊆t := fun a ha => (mem_insert.mp (sub ha)).resolve_left (fun eq => no (eq ▸ ha))
      have eq := eq_of_subset_of_card_le inc (by rw [qs,size])
      exact absent (eq ▸ present)
    have inc : q.erase y ⊆ t := fun a ha =>
      (mem_insert.mp (sub (mem_of_mem_erase ha))).resolve_left (mem_erase.mp ha).1
    have two : (q.erase y).card=2 := by rw [card_erase_of_mem yq,qs]
    refine ⟨q.erase y,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inc.trans ts,two⟩,?_⟩,
      mem_powersetCard.mpr ⟨inc,two⟩⟩
    rwa [insert_erase yq]
  have outside {y} (hy : y∈T) {p} (hp : p∈missing y) : y∉p := fun yp =>
    disjoint_left.mp disj ((mem_powersetCard.mp (mem_filter.mp hp).1).1 yp) hy
  have size (y) (hy : y∈T) : ((missing y).image (insert y)).card=(missing y).card := by
    apply card_image_of_injOn
    intro a ha b hb eq
    simpa [erase_insert (outside hy ha),erase_insert (outside hy hb)] using congrArg (fun q : Finset V => q.erase y) eq
  have separate : (T : Set V).PairwiseDisjoint (fun y => (missing y).image (insert y)) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro q hqa hqb
    obtain ⟨p,hp,eq⟩ := mem_image.mp hqa
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hqb
    have ar : a∈insert b r := eq ▸ mem_insert_self a p
    exact disjoint_left.mp disj ((mem_powersetCard.mp (mem_filter.mp hr).1).1 ((mem_insert.mp ar).resolve_left ne)) ha
  have dsize : D.card = ∑ y∈T, (missing y).card :=
    (card_biUnion separate).trans (sum_congr rfl size)
  rw [dsize,sum_mul]
  simpa using sum_le_sum cover

#print axioms forward_deficit
end Tetrahedron.Monochrome

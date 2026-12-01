import Mathlib

namespace Tetrahedron.Orientation
open Finset
abbrev Slot (U : Type*) := Fin 3 × Finset U × U
variable {U : Type*} [Fintype U] [DecidableEq U]

private theorem three_cycle : ∀ f : Fin 3 → Fin 3,
    (∀ i, f i ≠ i) → (∀ i, f (f i) ≠ i) →
      (∀ i, f i = i+1) ∨ (∀ i, f i = i+2) := by decide +kernel

private theorem third : ∀ (f : Fin 3 → Fin 3) (i j : Fin 3),
    ((∀ v, f v = v+1) ∨ (∀ v, f v = v+2)) → j≠i → j≠f i → f j=i := by decide +kernel

/-- Each pair of labels in class i chooses a different target class.
A slot (i,p,x) is a missing incidence from p to vertex x of its target.
Reciprocally targeted pairs must lose an incidence to avoid a tetrahedron.
With fewer than k−1 missing slots, all pairs follow the same cyclic direction. -/
theorem common_direction (target : Fin 3 → Finset U → Fin 3) (D : Finset (Slot U))
    (away : ∀ i p, p.card=2 → target i p≠i)
    (conflict : ∀ i j p q, p.card=2 → q.card=2 → target i p=j → target j q=i →
      (∃ x∈q, (i,p,x)∈D) ∨ (∃ x∈p, (j,q,x)∈D))
    (small : D.card + 1 < Fintype.card U) :
    (∀ i p, p.card=2 → target i p=i+1) ∨ (∀ i p, p.card=2 → target i p=i+2) := by
  classical
  let toClass (i : Fin 3) := D.filter (fun s => target s.1 s.2.1 = i)
  let dirty (i : Fin 3) := (toClass i).image (fun s => s.2.2)
  let good (i : Fin 3) := univ \ dirty i
  have clean {j p x i} (tgt : target j p=i) (hx : x∈good i) : (j,p,x)∉D := by
    intro mem
    exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨(j,p,x),mem_filter.mpr ⟨mem,tgt⟩,rfl⟩)
  have nbad (i) : (dirty i).card ≤ (toClass i).card := card_image_le
  have split (i) : (good i).card + (dirty i).card = Fintype.card U := by
    simpa [good] using card_sdiff_add_card_eq_card (subset_univ (dirty i))
  have plenty (i) : 2 ≤ (good i).card := by
    have := (nbad i).trans (card_le_card (filter_subset ..))
    have := split i
    omega
  choose pair inPair using fun i => powersetCard_nonempty.mpr (plenty i)
  have pairok (i) := mem_powersetCard.mp (inPair i)
  let f (i : Fin 3) := target i (pair i)
  have noBack {i j} {p q : Finset U} (hp : p∈(good i).powersetCard 2)
      (hq : q∈(good j).powersetCard 2) (tgt : target i p=j) : target j q≠i := by
    intro back
    rcases conflict i j p q (mem_powersetCard.mp hp).2 (mem_powersetCard.mp hq).2 tgt back with
      ⟨x,hx,slot⟩|⟨x,hx,slot⟩
    · exact clean tgt ((mem_powersetCard.mp hq).1 hx) slot
    · exact clean back ((mem_powersetCard.mp hp).1 hx) slot
  have cyc := three_cycle f (fun i => away i _ (pairok i).2)
    (fun i => noBack (inPair i) (inPair (f i)) rfl)
  have regular {i p} (hp : p∈(good i).powersetCard 2) : target i p=f i := by
    by_contra different
    have back := third f i (target i p) cyc (away i p (mem_powersetCard.mp hp).2) different
    exact noBack hp (inPair (target i p)) rfl back
  have allPairs (i p) (size : p.card=2) : target i p=f i := by
    by_contra different
    let j := target i p
    have ji : j≠i := away i p size
    have back : f j=i := third f i j cyc ji different
    obtain ⟨z,hz⟩ := card_pos.mp (by have := plenty j; omega : 0 < (good j).card)
    let S := (good j).erase z
    have pick (v : S) : ∃ slot ∈ D \ toClass j, slot.1=j ∧ slot.2.1=({z,v.val} : Finset U) := by
      let q : Finset U := {z,v.val}
      have ne : z≠v.val := (mem_erase.mp v.property).1.symm
      have two : q.card=2 := by simp [q,ne]
      have qgood : q⊆good j := by simp [q,insert_subset_iff,hz,(mem_erase.mp v.property).2]
      have toI : target j q=i := (regular (mem_powersetCard.mpr ⟨qgood,two⟩)).trans back
      rcases conflict i j p q size two rfl toI with ⟨x,hx,slot⟩|⟨x,_,slot⟩
      · exact (clean (show target i p=j from rfl) (qgood hx) slot).elim
      · refine ⟨(j,q,x),mem_sdiff.mpr ⟨slot,?_⟩,rfl,rfl⟩
        exact fun m => ji (toI.symm.trans (mem_filter.mp m).2).symm
    choose g memG prop using pick
    have inj : Function.Injective g := by
      intro x y eq
      have pairs := (prop x).2.symm.trans ((congrArg (fun s : Slot U => s.2.1) eq).trans (prop y).2)
      have xy : x.val∈({z,y.val} : Finset U) := pairs ▸ (by simp : x.val∈({z,x.val} : Finset U))
      exact Subtype.ext (by simpa [(mem_erase.mp x.property).1] using xy)
    have lim : S.card ≤ (D \ toClass j).card := by
      let R := D \ toClass j
      let h (v : S) : R := ⟨g v,memG v⟩
      simpa using Fintype.card_le_of_injective h (fun a b he => inj (congrArg Subtype.val he))
    have ss : S.card = (good j).card - 1 := card_erase_of_mem hz
    have part := card_sdiff_add_card_eq_card (filter_subset (fun s : Slot U => target s.1 s.2.1 = j) D)
    change (D \ toClass j).card + (toClass j).card = D.card at part
    have := nbad j
    have := split j
    omega
  exact cyc.imp (fun h i p hp => (allPairs i p hp).trans (h i))
    (fun h i p hp => (allPairs i p hp).trans (h i))

#print axioms common_direction
end Tetrahedron.Orientation

import Mathlib

namespace Tetrahedron.MixedDeficit
open Finset
variable {V : Type*} [DecidableEq V]

def neighbors (H : Finset (Finset V)) (p : Finset V) (S : Finset V) :=
  S.filter (fun x => insert x p ∈ H)

def holes (H : Finset (Finset V)) (A : Finset V) (q : V × V) :=
  A.filter (fun x => ({x,q.1,q.2} : Finset V) ∉ H)

theorem missing_rainbow (H : Finset (Finset V))
    (free : ∀ K : Finset V, K.card=4 → ¬ K.powersetCard 3 ⊆ H)
    {a b y z : V} (ab : a≠b) (ay : a≠y) (az : a≠z) (by' : b≠y) (bz : b≠z) (yz : y≠z)
    (hy : insert y {a,b} ∈ H) (hz : insert z {a,b} ∈ H) :
    ({a,y,z} : Finset V) ∉ H ∨ ({b,y,z} : Finset V) ∉ H := by
  classical
  by_contra! all
  apply free {a,b,y,z} (by simp [ab,ay,az,by',bz,yz])
  intro t ht
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
  have eq (u : Finset V) (su : t ⊆ u) (cu : u.card=3) : t=u :=
    eq_of_subset_of_card_le su (by omega)
  by_cases ha : a ∈ t
  · by_cases hb : b∈t
    · by_cases ym : y∈t
      · have sub' : insert y {a,b} ⊆ t := by simp [insert_subset_iff,ha,hb,ym]
        exact (eq_of_subset_of_card_le sub' (by simp [sz,ab,Ne.symm ay,Ne.symm by'] )) ▸ hy
      · have su : t ⊆ insert z {a,b} := by
          intro v hv
          have h := sub hv
          simp only [mem_insert,mem_singleton] at h ⊢
          rcases h with h|h|h|h <;> first | tauto | exact (ym (h ▸ hv)).elim
        exact (eq _ su (by simp [ab,Ne.symm az,Ne.symm bz])) ▸ hz
    · have su : t ⊆ {a,y,z} := by
        intro v hv
        have h := sub hv
        simp only [mem_insert,mem_singleton] at h ⊢
        rcases h with h|h|h|h <;> first | tauto | exact (hb (h ▸ hv)).elim
      exact (eq _ su (by simp [ay,az,yz])) ▸ all.1
  · have su : t ⊆ {b,y,z} := fun v hv => (mem_insert.mp (sub hv)).resolve_left (fun e => ha (e ▸ hv))
    exact (eq _ su (by simp [by',bz,yz])) ▸ all.2

/-- A pair in A cannot extend to both y in B and z in C unless at least
one of the corresponding rainbow triples is absent. Count every pair of
extensions, charging each missing rainbow triple at most |A|−1 times. -/
theorem mixed_product (H : Finset (Finset V)) (A B C : Finset V)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (free : ∀ K : Finset V, K.card=4 → ¬ K.powersetCard 3 ⊆ H) :
    (∑ p∈A.powersetCard 2, (neighbors H p B).card * (neighbors H p C).card) ≤
      (∑ q∈B ×ˢ C, (holes H A q).card) * (A.card-1) := by
  classical
  let P := A.powersetCard 2
  let Q := B ×ˢ C
  let r := fun (p : Finset V) (q : V × V) => insert q.1 p ∈ H ∧ insert q.2 p ∈ H
  have count (p) : (Q.bipartiteAbove r p).card = (neighbors H p B).card*(neighbors H p C).card := by
    rw [← card_product]
    congr 1
    ext q
    simp [Q,r,neighbors,bipartiteAbove,and_assoc,and_left_comm]
  have bound (q) (hq : q∈Q) : (P.bipartiteBelow r q).card ≤ (holes H A q).card*(A.card-1) := by
    let star (x : V) := (A.erase x).image (fun t => ({x,t} : Finset V))
    have sub : P.bipartiteBelow r q ⊆ (holes H A q).biUnion star := by
      intro p hp
      obtain ⟨hp,hy,hz⟩ := mem_filter.mp hp
      obtain ⟨pa,ps⟩ := mem_powersetCard.mp hp
      obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp ps
      have aA : a∈A := pa (by simp)
      have bA : b∈A := pa (by simp)
      obtain ⟨yB,zC⟩ := mem_product.mp hq
      have ne_of_dis {S T : Finset V} (dis : Disjoint S T) {v w} (hv : v∈S) (hw : w∈T) : v≠w := by
        rintro rfl
        exact disjoint_left.mp dis hv hw
      rcases missing_rainbow H free ne (ne_of_dis ab aA yB) (ne_of_dis ac aA zC)
        (ne_of_dis ab bA yB) (ne_of_dis ac bA zC) (ne_of_dis bc yB zC) hy hz with left|right
      · exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨aA,left⟩,
          mem_image.mpr ⟨b,mem_erase.mpr ⟨ne.symm,bA⟩,rfl⟩⟩
      · exact mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨bA,right⟩,
          mem_image.mpr ⟨a,mem_erase.mpr ⟨ne,aA⟩,pair_comm ..⟩⟩
    have lim (x) (hx : x∈holes H A q) : (star x).card ≤ A.card-1 :=
      card_image_le.trans_eq (card_erase_of_mem (mem_filter.mp hx).1)
    calc
      _ ≤ _ := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _∈holes H A q, (A.card-1) := sum_le_sum lim
      _ = _ := by simp
  rw [sum_mul]
  calc
    _ = ∑ p∈P,(Q.bipartiteAbove r p).card := sum_congr rfl (fun p _ => (count p).symm)
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ _ := sum_le_sum bound

#print axioms mixed_product
end Tetrahedron.MixedDeficit

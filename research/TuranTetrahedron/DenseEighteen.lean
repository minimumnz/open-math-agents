import NineteenBound
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]

theorem three_deletion_inequality (F : Finset (Finset V)) (x y z : V) :
    (deleteAt F x).card + (deleteAt F y).card + (deleteAt F z).card +
      (deleteAt (deleteAt (deleteAt F x) y) z).card ≤
    F.card + (deleteAt (deleteAt F x) y).card + (deleteAt (deleteAt F x) z).card +
      (deleteAt (deleteAt F y) z).card := by
  have sub : pairDegree (deleteAt F x) y z ≤ pairDegree F y z := by
    apply card_le_card
    intro t ht
    obtain ⟨old,hy,hz⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(mem_filter.mp old).1,hy,hz⟩
  have one := pair_delete_count F y z
  have two := pair_delete_count (deleteAt F x) y z
  omega

theorem eighteen_regular_deletion {S : Finset V} {F : Finset (Finset V)}
    (valid : Valid S F) (size : S.card=18) (edges : F.card=486) (up : Bound V 17 405)
    {x : V} (hx : x∈S) : (deleteAt F x).card=405 := by
  have cap (y) (hy : y∈S) : (deleteAt F y).card≤405 :=
    up _ _ (by rw [card_erase_of_mem hy,size]) (omit_valid valid y)
  have sum : ∑ y∈S,(405-(deleteAt F y).card)=0 := by
    rw [sum_tsub_distrib _ cap,omit_sum valid]
    simp [size,edges]
  have le := single_le_sum (s:=S) (f:=fun y => 405-(deleteAt F y).card) (fun _ _ => Nat.zero_le _) hx
  have ux := cap x hx
  omega

/-- A core with at least 274 triples on fifteen vertices in an extremal eighteen-vertex
family extends to a largest sixteen-vertex family using a restored vertex. -/
theorem eighteen_dense_pair_of_large_core {S : Finset V} {F : Finset (Finset V)}
    (valid : Valid S F) (size : S.card=18) (edges : F.card=486) (up : Bound V 17 405)
    (b16 : Bound V 16 335) {x y z : V} (hx : x∈S) (hy : y∈S.erase x)
    (hz : z∈(S.erase x).erase y) (core : 274 ≤ (deleteAt (deleteAt (deleteAt F x) y) z).card) :
    (deleteAt (deleteAt F x) y).card=335 ∨ (deleteAt (deleteAt F x) z).card=335 ∨
    (deleteAt (deleteAt F y) z).card=335 := by
  have xz := mem_of_mem_erase hz
  have yS := mem_of_mem_erase hy
  have yz : z∈S.erase y := mem_erase.mpr ⟨ne_of_mem_erase hz,mem_of_mem_erase xz⟩
  have cap (a b) (ha : a∈S) (hb : b∈S.erase a) : (deleteAt (deleteAt F a) b).card≤335 :=
    b16 _ _ (by rw [card_erase_of_mem hb,card_erase_of_mem ha,size]) (omit_valid (omit_valid valid a) b)
  have q := three_deletion_inequality F x y z
  rw [eighteen_regular_deletion valid size edges up hx,eighteen_regular_deletion valid size edges up yS,
    eighteen_regular_deletion valid size edges up (mem_of_mem_erase xz),edges] at q
  have := cap x y hx hy
  have := cap x z hx xz
  have := cap y z yS yz
  omega

/-- A 275-triple core on fifteen vertices in an extremal eighteen-vertex
family extends to a largest sixteen-vertex family using a restored vertex. -/
theorem eighteen_dense_pair {S : Finset V} {F : Finset (Finset V)}
    (valid : Valid S F) (size : S.card=18) (edges : F.card=486) (up : Bound V 17 405)
    (b16 : Bound V 16 335) {x y z : V} (hx : x∈S) (hy : y∈S.erase x)
    (hz : z∈(S.erase x).erase y) (core : (deleteAt (deleteAt (deleteAt F x) y) z).card=275) :
    (deleteAt (deleteAt F x) y).card=335 ∨ (deleteAt (deleteAt F x) z).card=335 ∨
    (deleteAt (deleteAt F y) z).card=335 :=
  eighteen_dense_pair_of_large_core valid size edges up b16 hx hy hz (by omega)

theorem three_deletion_of_edge (F : Finset (Finset V)) {x y z : V}
    (present : {x,y,z} ∈ F) :
    (deleteAt F x).card + (deleteAt F y).card + (deleteAt F z).card +
      (deleteAt (deleteAt (deleteAt F x) y) z).card <
    F.card + (deleteAt (deleteAt F x) y).card + (deleteAt (deleteAt F x) z).card +
      (deleteAt (deleteAt F y) z).card := by
  have strict : pairDegree (deleteAt F x) y z < pairDegree F y z := by
    apply card_lt_card
    apply ssubset_iff_subset_not_subset.mpr
    constructor
    · intro t ht
      obtain ⟨old,hy,hz⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(mem_filter.mp old).1,hy,hz⟩
    · intro back
      have pos : {x,y,z} ∈ F.filter (fun t => y∈t ∧ z∈t) :=
        mem_filter.mpr ⟨present,by simp,by simp⟩
      have absent := (mem_filter.mp (mem_filter.mp (back pos)).1).2
      exact absent (by simp)
  have one := pair_delete_count F y z
  have two := pair_delete_count (deleteAt F x) y z
  omega

theorem eighteen_sparse_core_complement {S : Finset V} {F : Finset (Finset V)}
    (valid : Valid S F) (size : S.card=18) (edges : F.card=486) (up : Bound V 17 405)
    {x y z : V} (hx : x∈S) (hy : y∈S) (hz : z∈S)
    (xy : (deleteAt (deleteAt F x) y).card≤334)
    (xz : (deleteAt (deleteAt F x) z).card≤334)
    (yz : (deleteAt (deleteAt F y) z).card≤334)
    (core : 273 ≤ (deleteAt (deleteAt (deleteAt F x) y) z).card) :
    {x,y,z} ∉ F ∧ (deleteAt (deleteAt F x) y).card=334 ∧
      (deleteAt (deleteAt F x) z).card=334 ∧ (deleteAt (deleteAt F y) z).card=334 := by
  have h1 := eighteen_regular_deletion valid size edges up hx
  have h2 := eighteen_regular_deletion valid size edges up hy
  have h3 := eighteen_regular_deletion valid size edges up hz
  have le := three_deletion_inequality F x y z
  constructor
  · intro mem
    have lt := three_deletion_of_edge F mem
    omega
  · omega

/-- If every double deletion has at most 334 triples, each vertex has
at least nine partners attaining 334, and every such pair has codegree ten. -/
theorem eighteen_sparse_partners {S : Finset V} {F : Finset (Finset V)}
    (valid : Valid S F) (size : S.card=18) (edges : F.card=486) (up : Bound V 17 405)
    {x : V} (hx : x∈S) (sparse : ∀ y∈S.erase x, (deleteAt (deleteAt F x) y).card≤334) :
    (∀ y∈S.erase x, pairDegree F x y ≤ 10) ∧
    9 ≤ ((S.erase x).filter (fun y => pairDegree F x y=10)).card := by
  have dx := eighteen_regular_deletion valid size edges up hx
  have eq (y) (hy : y∈S.erase x) :
      (deleteAt (deleteAt F x) y).card = 324+pairDegree F x y := by
    have e := pair_delete_count F x y
    rw [edges,dx,eighteen_regular_deletion valid size edges up (mem_of_mem_erase hy)] at e
    omega
  constructor
  · intro y hy
    have := sparse y hy
    rw [eq y hy] at this
    omega
  · have m := deletion_multiplicity (omit_valid valid x) sparse
    have same : ((S.erase x).filter (fun y => (deleteAt (deleteAt F x) y).card=334)) =
        (S.erase x).filter (fun y => pairDegree F x y=10) := by
      ext y
      simp only [mem_filter]
      constructor <;> rintro ⟨hy,h⟩ <;> refine ⟨hy,?_⟩ <;> have := eq y hy <;> omega
    simpa [same,card_erase_of_mem hx,size,dx] using m

/-- From each fixed vertex of a regular maximum, two more deletions
can be chosen retaining at least 272 triples. -/
theorem eighteen_has_272_core {S : Finset V} {F : Finset (Finset V)}
    (valid : Valid S F) (size : S.card=18) (edges : F.card=486) (up : Bound V 17 405)
    {x : V} (hx : x∈S) :
    ∃ y∈S.erase x, ∃ z∈(S.erase x).erase y,
      272 ≤ (deleteAt (deleteAt (deleteAt F x) y) z).card := by
  have sx : (S.erase x).card=17 := by rw [card_erase_of_mem hx,size]
  have dx := eighteen_regular_deletion valid size edges up hx
  obtain ⟨y,hy,dy⟩ := heavy_vertex (b:=333) (omit_valid valid x) (by rw [sx,dx]; decide)
  have sy : ((S.erase x).erase y).card=16 := by rw [card_erase_of_mem hy,sx]
  obtain ⟨z,hz,dz⟩ := heavy_vertex (b:=271) (omit_valid (omit_valid valid x) y) (by rw [sy]; omega)
  exact ⟨y,hy,z,hz,dz⟩

#print axioms eighteen_has_272_core
#print axioms eighteen_sparse_partners
#print axioms eighteen_dense_pair_of_large_core
#print axioms eighteen_sparse_core_complement
end Tetrahedron

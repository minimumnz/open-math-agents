import Mathlib

/-! Assign distinct deleted cyclic faces to additions supported on marked pairs. -/
namespace Tetrahedron.MarkedPairs
open Finset

variable {M U : Type*} [DecidableEq M] [DecidableEq U] [AddCommGroup U]
abbrev Vertex (M U : Type*) := Fin 3 × (M ⊕ U)
abbrev Label (M U : Type*) := Fin 3 × M × M × U

def mark (i : Fin 3) (a : M) : Vertex M U := (i,Sum.inl a)
def other (i : Fin 3) (z : U) : Vertex M U := (i,Sum.inr z)

def points (e : M ↪ U) (x : Label M U) : Fin 4 → Vertex M U :=
  ![mark x.1 x.2.1, mark (x.1+1) x.2.2.1, other (x.1+1) x.2.2.2,
    other (x.1+2) (e x.2.1 + e x.2.2.1 + x.2.2.2)]

def tetra (e : M ↪ U) (x : Label M U) := univ.image (points e x)
def face (e : M ↪ U) (x : Label M U) (j : Fin 4) :=
  (univ.erase j).image (points e x)

private theorem color_ne (i : Fin 3) : i ≠ i+1 ∧ i ≠ i+2 ∧ i+1 ≠ i+2 := by
  revert i; decide

omit [DecidableEq M] [DecidableEq U] in
private theorem distinct_points (e : M ↪ U) (x : Label M U) : Function.Injective (points e x) := by
  intro a b eq
  have h := color_ne x.1
  fin_cases a <;> fin_cases b <;> simp_all [points,mark,other,Prod.mk.injEq]

theorem tetra_card (e : M ↪ U) (x : Label M U) : (tetra e x).card=4 := by
  rw [tetra,card_image_of_injective _ (distinct_points e x)]
  decide

theorem faces (e : M ↪ U) (x : Label M U) (q : Finset (Vertex M U)) :
    q ∈ (tetra e x).powersetCard 3 ↔ ∃ j, q = face e x j := by
  classical
  constructor
  · intro h
    obtain ⟨sub,three⟩ := mem_powersetCard.mp h
    have one : ((tetra e x) \ q).card=1 := by rw [card_sdiff_of_subset sub,tetra_card,three]
    obtain ⟨v,hv⟩ := card_eq_one.mp one
    have mem : v∈(tetra e x) \ q := by simp [hv]
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_sdiff.mp mem).1
    refine ⟨j,?_⟩
    ext w
    constructor
    · intro hw
      obtain ⟨a,_,rfl⟩ := mem_image.mp (sub hw)
      exact mem_image.mpr ⟨a,mem_erase.mpr ⟨fun eq => (mem_sdiff.mp mem).2 (eq ▸ hw),mem_univ _⟩,rfl⟩
    · intro hw
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
      by_contra no
      have miss : points e x a ∈ (tetra e x) \ q :=
        mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ a),no⟩
      rw [hv,mem_singleton] at miss
      exact (mem_erase.mp ha).1 (distinct_points e x miss)
  · rintro ⟨j,rfl⟩
    apply mem_powersetCard.mpr
    refine ⟨image_subset_image (erase_subset ..),?_⟩
    rw [face,card_image_of_injective _ (distinct_points e x),card_erase_of_mem (mem_univ j)]
    decide

/-- The fibre marks M and unmarked vertices U use a common labelling across
colours. The missing fourth coordinate gives three canonical faces and one
noncanonical face. -/
def cyclicFace (q : Finset (Vertex M U)) : Prop :=
  (∀ i, (q.filter (fun v => v.1=i)).card=1) ∨
  ∃ i, (q.filter (fun v => v.1=i)).card=2 ∧ (q.filter (fun v => v.1=i+1)).card=1

private def colors (i : Fin 3) : Fin 4 → Fin 3 := ![i,i+1,i+1,i+2]

private theorem colored (i : Fin 3) (j : Fin 4) :
    ((∀ c, ((univ.erase j).filter (fun a => colors i a=c)).card=1) ∨
    ∃ c, ((univ.erase j).filter (fun a => colors i a=c)).card=2 ∧
         ((univ.erase j).filter (fun a => colors i a=c+1)).card=1) ↔ j≠3 := by
  revert i j
  decide +kernel

theorem face_cyclic (e : M ↪ U) (x : Label M U) (j : Fin 4) :
    cyclicFace (face e x j) ↔ j≠3 := by
  have col (a : Fin 4) : (points e x a).1 = colors x.1 a := by fin_cases a <;> rfl
  have cnt (c : Fin 3) : ((face e x j).filter (fun v => v.1=c)).card =
      ((univ.erase j).filter (fun a => colors x.1 a=c)).card := by
    rw [face,filter_image,card_image_of_injective _ (distinct_points e x)]
    simp_rw [col]
  unfold cyclicFace
  simp_rw [cnt]
  exact colored _ _

private def role (i : Fin 3) : Fin 4 → Fin 3 × Bool :=
  ![(i,false),(i+1,false),(i+1,true),(i+2,true)]

private def shape (v : Vertex M U) : Fin 3 × Bool :=
  (v.1, v.2.elim (fun _ => false) (fun _ => true))

omit [DecidableEq M] [DecidableEq U] in
private theorem point_shape (e : M ↪ U) (x : Label M U) (a : Fin 4) :
    shape (points e x a) = role x.1 a := by fin_cases a <;> rfl

private theorem identify_role : ∀ i : Fin 3, Function.Injective (role i) := by
  decide +kernel

private theorem identify_face : ∀ (i h : Fin 3) (j l : Fin 4),
    (univ.erase j).image (role i) = (univ.erase l).image (role h) → i=h ∧ j=l := by
  decide +kernel

private theorem footprint (e : M ↪ U) (x : Label M U) (j : Fin 4) :
    (face e x j).image shape = (univ.erase j).image (role x.1) := by
  rw [face,image_image]
  exact image_congr (fun a _ => point_shape e x a)

/-- All the tetrahedra used in the charge have disjoint sets of faces.
The sum in the fourth coordinate recovers a missing label by cancellation. -/
theorem unique_face (e : M ↪ U) {x y : Label M U} {j l : Fin 4}
    (eq : face e x j = face e y l) : x=y ∧ j=l := by
  have projected := congrArg (Finset.image shape) eq
  rw [footprint,footprint] at projected
  obtain ⟨ci,rfl⟩ := identify_face _ _ _ _ projected
  have same (a : Fin 4) (ha : a ≠ j) : points e x a = points e y a := by
    have hx : points e x a ∈ face e y j := eq ▸ mem_image_of_mem _ (mem_erase.mpr ⟨ha,mem_univ _⟩)
    obtain ⟨b,_,hp⟩ := mem_image.mp hx
    have hr := congrArg shape hp
    rw [point_shape,point_shape,ci] at hr
    exact (identify_role _ hr) ▸ hp.symm
  obtain ⟨i,a,b,z⟩ := x
  obtain ⟨h,a',b',z'⟩ := y
  change i=h at ci
  subst h
  have A (hj : (0 : Fin 4) ≠ j) : a=a' := by simpa [points,mark] using same 0 hj
  have B (hj : (1 : Fin 4) ≠ j) : b=b' := by simpa [points,mark] using same 1 hj
  have Z (hj : (2 : Fin 4) ≠ j) : z=z' := by simpa [points,other] using same 2 hj
  have W (hj : (3 : Fin 4) ≠ j) : e a + e b + z = e a' + e b' + z' := by
    simpa [points,other] using same 3 hj
  refine ⟨?_,rfl⟩
  fin_cases j
  · obtain rfl := B (by decide)
    obtain rfl := Z (by decide)
    have h := e.injective (add_right_cancel (add_right_cancel (W (by decide))))
    simp [h]
  · obtain rfl := A (by decide)
    obtain rfl := Z (by decide)
    have h := e.injective (add_left_cancel (add_right_cancel (W (by decide))))
    simp [h]
  · obtain rfl := A (by decide)
    obtain rfl := B (by decide)
    have h := add_left_cancel (W (by decide))
    simp [h]
  · simp [A (by decide),B (by decide),Z (by decide)]

/-- Every added reverse-cyclic triple with two differently coloured marks
and an unmarked third vertex costs its own deleted cyclic triple. -/
theorem marked_pair_bound (e : M ↪ U) (H C : Finset (Finset (Vertex M U)))
    (free : ∀ K : Finset (Vertex M U), K.card=4 → ¬ K.powersetCard 3 ⊆ H)
    (canon : ∀ q : Finset (Vertex M U), q.card=3 → cyclicFace q → q∈C)
    (B : Finset (Label M U)) (present : ∀ x∈B, face e x 3 ∈ H) :
    B.card ≤ (C \ H).card := by
  classical
  have find (x : B) : ∃ j : Fin 4, face e x.val j ∈ C \ H := by
    obtain ⟨q,hq,absent⟩ := not_subset.mp (free _ (tetra_card e x.val))
    obtain ⟨j,eq⟩ := (faces e x.val q).mp hq
    have ne : j≠3 := by
      rintro rfl
      exact absent (eq ▸ present x.val x.property)
    refine ⟨j,mem_sdiff.mpr ⟨canon _ ?_ ((face_cyclic e _ _).mpr ne),eq ▸ absent⟩⟩
    exact eq ▸ (mem_powersetCard.mp hq).2
  choose j deleted using find
  let missing := C \ H
  let f (x : B) : missing := ⟨face e x.val (j x), deleted x⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (unique_face e (congrArg Subtype.val h)).1
  simpa using Fintype.card_le_of_injective f inj

/-- If every added triple is of the marked-pair form, arbitrary deletions
cannot produce more triples than the cyclic family. -/
theorem no_improvement (e : M ↪ U) (H C : Finset (Finset (Vertex M U)))
    (free : ∀ K : Finset (Vertex M U), K.card=4 → ¬ K.powersetCard 3 ⊆ H)
    (canon : ∀ q : Finset (Vertex M U), q.card=3 → cyclicFace q → q∈C)
    (added : ∀ q ∈ H \ C, ∃ x : Label M U, face e x 3 = q) : H.card ≤ C.card := by
  classical
  let extra := H \ C
  choose label represented using fun q : extra => added q.val q.property
  let B := (univ : Finset extra).image label
  have inj : Function.Injective label := fun x y eq => Subtype.ext
    ((represented x).symm.trans ((congrArg (fun u => face e u 3) eq).trans (represented y)))
  have cost := marked_pair_bound e H C free canon B (by
    intro x hx
    obtain ⟨q,_,rfl⟩ := mem_image.mp hx
    rw [represented]
    exact (mem_sdiff.mp q.property).1)
  have size : B.card = (H \ C).card := by
    rw [show B = univ.image label from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  rw [size] at cost
  have first := card_sdiff_add_card_inter H C
  have second := card_sdiff_add_card_inter C H
  rw [inter_comm C H] at second
  omega

#print axioms unique_face
#print axioms marked_pair_bound
#print axioms no_improvement
end Tetrahedron.MarkedPairs

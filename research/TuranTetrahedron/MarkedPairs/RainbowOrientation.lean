import OrientationStability
import RainbowCore
import Monochrome

namespace Tetrahedron.Orientation
open Finset
variable {U : Type*} [Fintype U] [DecidableEq U]

def inClass (i : Fin 3) : U ↪ Fin 3 × U := ⟨Prod.mk i,fun _ _ h => congrArg Prod.snd h⟩
@[simp] theorem inClass_apply (i : Fin 3) (x : U) : inClass i x = (i,x) := rfl
def mixedEdge (i : Fin 3) (p : Finset U) (j : Fin 3) (x : U) := insert (j,x) (p.map (inClass i))
def outside (H : Finset (Finset (Fin 3 × U))) (i : Fin 3) (p : Finset U) (j : Fin 3) :=
  j≠i ∧ ∃ x, mixedEdge i p j x ∈ H

noncomputable def direction (H : Finset (Finset (Fin 3 × U))) (i : Fin 3) (p : Finset U) : Fin 3 := by
  classical exact if h : ∃ j, outside H i p j then h.choose else i+1

def slots (U : Type*) [Fintype U] [DecidableEq U] : Finset (Slot U) :=
  univ ×ˢ ((univ.powersetCard 2) ×ˢ univ)

noncomputable def missing (H : Finset (Finset (Fin 3 × U))) :=
  (slots U).filter (fun s => mixedEdge s.1 s.2.1 (direction H s.1 s.2.1) s.2.2 ∉ H)

private theorem away (H : Finset (Finset (Fin 3 × U))) (i : Fin 3) (p : Finset U) : direction H i p ≠ i := by
  classical
  unfold direction
  split
  next h => exact h.choose_spec.1
  next => fin_cases i <;> decide

private theorem mem_slots (i : Fin 3) (p : Finset U) (x : U) :
    (i,p,x) ∈ slots U ↔ p.card=2 := by simp [slots]

private theorem mem_missing (H : Finset (Finset (Fin 3 × U))) {i : Fin 3} {p : Finset U} {x : U}
    (hp : p.card=2) :
    (i,p,x)∈missing H ↔ mixedEdge i p (direction H i p) x ∉ H := by simp [missing,mem_slots,hp]

def FullRainbow (H : Finset (Finset (Fin 3 × U))) : Prop :=
  ∀ a b d : Fin 3 × U, a.1≠b.1 → b.1≠d.1 → d.1≠a.1 → {a,b,d}∈H

def Free (H : Finset (Finset (Fin 3 × U))) : Prop :=
  ∀ K : Finset (Fin 3 × U), K.card=4 → ¬ K.powersetCard 3 ⊆ H

theorem supported (H : Finset (Finset (Fin 3 × U))) (free : Free H) (rain : FullRainbow H)
    (i : Fin 3) {p : Finset U} (two : p.card=2) (j : Fin 3) (hj : outside H i p j) :
    direction H i p=j := by
  classical
  have ex : ∃ h, outside H i p h := ⟨j,hj⟩
  unfold direction
  rw [dif_pos ex]
  obtain ⟨hne,x,hx⟩ := ex.choose_spec
  obtain ⟨jne,y,hy⟩ := hj
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp two
  apply MixedDeficit.one_target H Prod.fst free rain (a := (i,a)) (b := (i,b))
    (y := (ex.choose,x)) (z := (j,y)) (by simp [ab]) rfl hne jne
  · simpa [mixedEdge] using hx
  · simpa [mixedEdge] using hy

private theorem no_reciprocal (H : Finset (Finset (Fin 3 × U))) (free : Free H)
    (i j : Fin 3) (p q : Finset U) (ps : p.card=2) (qs : q.card=2) (ij : direction H i p=j)
    (ji : direction H j q=i) :
    (∃ x∈q, (i,p,x)∈missing H) ∨ (∃ x∈p, (j,q,x)∈missing H) := by
  classical
  by_contra! full
  have all1 (x) (hx : x∈q) : mixedEdge i p j x ∈ H := by
    by_contra h; exact full.1 x hx ((mem_missing H ps).mpr (by rwa [ij]))
  have all2 (x) (hx : x∈p) : mixedEdge j q i x ∈ H := by
    by_contra h; exact full.2 x hx ((mem_missing H qs).mpr (by rwa [ji]))
  have diff : i ≠ j := fun e => away H i p (ij.trans e.symm)
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp ps
  obtain ⟨y,z,yz,rfl⟩ := card_eq_two.mp qs
  have m := MixedDeficit.missing_rainbow H free (a := (i,a)) (b := (i,b)) (y := (j,y)) (z := (j,z))
    (by simp [ab]) (by simp [diff]) (by simp [diff]) (by simp [diff]) (by simp [diff]) (by simp [yz])
    (by simpa [mixedEdge] using all1 y (by simp))
    (by simpa [mixedEdge] using all1 z (by simp))
  rcases m with h|h
  · exact h (by simpa [mixedEdge] using all2 a (by simp))
  · exact h (by simpa [mixedEdge] using all2 b (by simp))

/-- For the actual two-colour triples, fewer than k−1 absent incidences in
the chosen directions force a single orientation across the whole system. -/
theorem rainbow_stability (H : Finset (Finset (Fin 3 × U))) (free : Free H) (rain : FullRainbow H)
    (small : (missing H).card + 1 < Fintype.card U) :
    (∀ i p j, p.card=2 → outside H i p j → j=i+1) ∨
    (∀ i p j, p.card=2 → outside H i p j → j=i+2) := by
  have dir := common_direction (direction H) (missing H) (fun i p _ => away H i p)
    (no_reciprocal H free) small
  exact dir.imp (fun h i p j two present => (supported H free rain i two j present).symm.trans (h i p two))
    (fun h i p j two present => (supported H free rain i two j present).symm.trans (h i p two))

#print axioms supported
#print axioms rainbow_stability
end Tetrahedron.Orientation

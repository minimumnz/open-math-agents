import NineteenBound
namespace Tetrahedron
open Finset
variable {V : Type*} [DecidableEq V]

/-- Choose a largest deletion. Averaging bounds its size from below. -/
theorem maximizing_deletion {S : Finset V} {F : Finset (Finset V)} (h : Valid S F)
    (nonempty : S.Nonempty) {b : ℕ} (avg : S.card*b < F.card*(S.card-3)) :
    ∃ x∈S, b<(deleteAt F x).card ∧ ∀ y∈S, (deleteAt F y).card≤(deleteAt F x).card := by
  obtain ⟨w,hw,gt⟩ := heavy_vertex h avg
  obtain ⟨x,hx,top⟩ := exists_max_image S (fun u => (deleteAt F u).card) nonempty
  exact ⟨x,hx,gt.trans_le (top w hw),top⟩

def LargestDeletion (S : Finset V) (F : Finset (Finset V)) (x : V) : Prop :=
  x∈S ∧ ∀ y∈S, (deleteAt F y).card ≤ (deleteAt F x).card

/-- Search exactly the chains obtained by repeatedly restoring a minimum-degree
vertex. The four possible (fourteen,fifteen) edge-count pairs are explicit. -/
theorem seventeen_max_chain (b14 : Bound V 14 220) (b15 : Bound V 15 275)
    (b16 : Bound V 16 335) {S : Finset V} {F : Finset (Finset V)}
    (h : Valid S F) (size : S.card=17) (edges : F.card=406) :
    ∃ x y z, LargestDeletion S F x ∧ LargestDeletion (S.erase x) (deleteAt F x) y ∧
      LargestDeletion ((S.erase x).erase y) (deleteAt (deleteAt F x) y) z ∧
      (deleteAt F x).card=335 ∧
      let p := (deleteAt (deleteAt F x) y).card
      let q := (deleteAt (deleteAt (deleteAt F x) y) z).card
      ((q=219 ∧ p=273) ∨ (q=220 ∧ (p=273 ∨ p=274 ∨ p=275))) := by
  obtain ⟨x,hx,low16,topx⟩ := maximizing_deletion h (card_pos.mp (by omega)) (b:=334)
    (by rw [size,edges]; decide)
  have s16 : (S.erase x).card=16 := by rw [card_erase_of_mem hx,size]
  have h16 := omit_valid h x
  have hi16 := b16 _ _ s16 h16
  have e16 : (deleteAt F x).card=335 := by omega
  obtain ⟨y,hy,low15,topy⟩ := maximizing_deletion h16 (card_pos.mp (by omega)) (b:=272)
    (by rw [s16,e16]; decide)
  have s15 : ((S.erase x).erase y).card=15 := by rw [card_erase_of_mem hy,s16]
  have h15 := omit_valid h16 y
  have hi15 := b15 _ _ s15 h15
  obtain ⟨z,hz,low14,topz⟩ := maximizing_deletion h15 (card_pos.mp (by omega)) (b:=218)
    (by rw [s15]; omega)
  have h14 := omit_valid h15 z
  have hi14 := b14 _ _ (by rw [card_erase_of_mem hz,s15]) h14
  have avg := omit_sum h15
  have total := sum_le_sum topz
  rw [avg] at total
  simp only [sum_const,nsmul_eq_mul,s15] at total
  refine ⟨x,y,z,⟨hx,topx⟩,⟨hy,topy⟩,⟨hz,topz⟩,e16,?_⟩
  dsimp
  omega

#print axioms seventeen_max_chain
end Tetrahedron

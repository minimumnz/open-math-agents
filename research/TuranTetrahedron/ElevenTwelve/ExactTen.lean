import TableSixRoot
import TableLink6Type0
import TableLink7Type0
import TableLink7Type1
import TableLink7Type2
import TableLink7Type3
import TableLink8Type0
import TableLink8Type1
import TableLink8Type2
import TableLink8Type3
import TableLink8Type4
import TableLink8Type5
import TableLink9Type0
import TableLink9Type1

/-! Exact ten-vertex tetrahedron bound from a saturated deletion and verified classifications. -/
namespace Tetrahedron
open Finset
theorem classification7 : Classified 7 23 classes7 := by
  apply lift_class SixRoot.classifies six (by decide) (by decide)
  intro T hT
  simp only [classes6,List.mem_cons,List.not_mem_nil,or_false] at hT
  rcases hT with rfl
  · exact Link6Type0.extend
theorem classification8 : Classified 8 36 classes8 := by
  apply lift_class classification7 seven_bound (by decide) (by decide)
  intro T hT
  simp only [classes7,List.mem_cons,List.not_mem_nil,or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · exact Link7Type0.extend
  · exact Link7Type1.extend
  · exact Link7Type2.extend
  · exact Link7Type3.extend
theorem classification9 : Classified 9 54 classes9 := by
  apply lift_class classification8 eight_bound (by decide) (by decide)
  intro T hT
  simp only [classes8,List.mem_cons,List.not_mem_nil,or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Link8Type0.extend
  · exact Link8Type1.extend
  · exact Link8Type2.extend
  · exact Link8Type3.extend
  · exact Link8Type4.extend
  · exact Link8Type5.extend
theorem classification10 : Classified 10 76 classes10 := by
  apply lift_class classification9 nine_bound (by decide) (by decide)
  intro T hT
  simp only [classes9,List.mem_cons,List.not_mem_nil,or_false] at hT
  rcases hT with rfl | rfl
  · exact Link9Type0.extend
  · exact Link9Type1.extend

theorem mapped_valid {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {S : Finset X} {F : Finset (Finset X)} (h : Valid S F) (g : X ↪ Y) :
    Valid (S.map g) (F.map (mapEmbedding g).toEmbedding) := by
  constructor
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_map.mp ht
    exact ⟨map_subset_map.mpr (h.1 p hp).1, by simpa using (h.1 p hp).2⟩
  · intro K ks sz full
    have member := mem_powersetCard.mpr ⟨ks,sz⟩
    rw [powersetCard_map] at member
    obtain ⟨p,hp,rfl⟩ := mem_map.mp member
    apply h.2 p (mem_powersetCard.mp hp).1 (mem_powersetCard.mp hp).2
    apply (map_subset_map (f:=(mapEmbedding g).toEmbedding)).mp
    simpa [mapEmbedding_apply,powersetCard_map] using full

theorem ten_sharp_bound {V : Type*} [DecidableEq V] : Bound V 10 75 := by
  apply transport_bound
  intro F h
  let g := Fin.valEmbedding (n:=10)
  have whole : univ.map g = range 10 := by decide
  have h' := mapped_valid h g
  rw [whole] at h'
  have upper := ten_bound _ _ (card_range 10) h'
  simp only [card_map] at upper
  by_contra! bad
  have sz : (F.map (mapEmbedding g).toEmbedding).card=76 := by rw [card_map]; omega
  obtain ⟨T,impossible,_⟩ := classification10 _ h' sz
  exact List.not_mem_nil impossible
#print axioms classification9
#print axioms ten_sharp_bound
end Tetrahedron

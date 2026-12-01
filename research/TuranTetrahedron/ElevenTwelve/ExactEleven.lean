import Ext8M36N0To53
import Ext8M36N1To53
import Ext8M36N2To53
import Ext8M36N3To53
import Ext8M36N4To53
import Ext8M36N5To53
import Ext9M53N0To75
import Ext9M53N1To75
import Ext9M53N2To75
import Ext9M53N3To75
import Ext9M53N4To75
import Ext9M53N5To75
import Ext9M53N6To75
import Ext9M53N7To75
import Ext9M53N8To75
import Ext9M53N9To75
import Ext9M53N10To75
import Ext9M53N11To75
import Ext9M53N12To75
import Ext9M53N13To75
import Ext9M53N14To75
import Ext9M53N15To75
import Ext9M53N16To75
import Ext9M53N17To75
import Ext9M53N18To75
import Ext9M53N19To75
import Ext9M53N20To75
import Ext9M53N21To75
import Ext9M53N22To75
import Ext9M53N23To75
import Ext9M53N24To75
import Ext9M53N25To75
import Ext9M54N0To75
import Ext9M54N1To75
import Ext10M75N0To103
import Ext10M75N1To103
import Ext10M75N2To103
import Ext10M75N3To103
import Ext10M75N4To103
import Ext10M75N5To103
import Ext10M75N6To103
import Ext10M75N7To103
import Ext10M75N8To103
import Ext10M75N9To103
import Ext10M75N10To103
import Ext10M75N11To103
import Ext10M75N12To103
import Ext10M75N13To103
import Ext10M75N14To103
import Ext10M75N15To103
import Ext10M75N16To103
import Ext10M75N17To103
import Ext10M75N18To103
import Ext10M75N19To103
import Twelve
namespace Tetrahedron
open Finset
theorem nine_near : Classified 9 53 types9m53 := by
  apply lift_class classification8 eight_bound (by decide) (by decide)
  intro T hT
  simp only [classes8, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Ext8M36N0To53.extend
  · exact Ext8M36N1To53.extend
  · exact Ext8M36N2To53.extend
  · exact Ext8M36N3To53.extend
  · exact Ext8M36N4To53.extend
  · exact Ext8M36N5To53.extend

theorem ten_classes : Classified 10 75 types10m75 := by
  refine lift_interval (n:=9) (low:=53) (high:=54) (old:=types9m53 ++ classes9) ?_ nine_bound (by decide) (by decide) ?_
  · intro F h lo hi
    by_cases z : F.card=53
    · obtain ⟨T,mem,cp⟩ := nine_near F h z
      exact ⟨T,List.mem_append_left _ mem,cp⟩
    · obtain ⟨T,mem,cp⟩ := classification9 F h (by omega)
      exact ⟨T,List.mem_append_right _ mem,cp⟩
  · intro T hT
    rcases List.mem_append.mp hT with hT | hT
    ·
      simp only [types9m53, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Ext9M53N0To75.extend
      · exact Ext9M53N1To75.extend
      · exact Ext9M53N2To75.extend
      · exact Ext9M53N3To75.extend
      · exact Ext9M53N4To75.extend
      · exact Ext9M53N5To75.extend
      · exact Ext9M53N6To75.extend
      · exact Ext9M53N7To75.extend
      · exact Ext9M53N8To75.extend
      · exact Ext9M53N9To75.extend
      · exact Ext9M53N10To75.extend
      · exact Ext9M53N11To75.extend
      · exact Ext9M53N12To75.extend
      · exact Ext9M53N13To75.extend
      · exact Ext9M53N14To75.extend
      · exact Ext9M53N15To75.extend
      · exact Ext9M53N16To75.extend
      · exact Ext9M53N17To75.extend
      · exact Ext9M53N18To75.extend
      · exact Ext9M53N19To75.extend
      · exact Ext9M53N20To75.extend
      · exact Ext9M53N21To75.extend
      · exact Ext9M53N22To75.extend
      · exact Ext9M53N23To75.extend
      · exact Ext9M53N24To75.extend
      · exact Ext9M53N25To75.extend
    ·
      simp only [classes9, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl
      · exact Ext9M54N0To75.extend
      · exact Ext9M54N1To75.extend

theorem no_eleven_103 : Classified 11 103 types11m103 := by
  apply lift_class ten_classes ten_sharp_bound (by decide) (by decide)
  intro T hT
  simp only [types10m75, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Ext10M75N0To103.extend
  · exact Ext10M75N1To103.extend
  · exact Ext10M75N2To103.extend
  · exact Ext10M75N3To103.extend
  · exact Ext10M75N4To103.extend
  · exact Ext10M75N5To103.extend
  · exact Ext10M75N6To103.extend
  · exact Ext10M75N7To103.extend
  · exact Ext10M75N8To103.extend
  · exact Ext10M75N9To103.extend
  · exact Ext10M75N10To103.extend
  · exact Ext10M75N11To103.extend
  · exact Ext10M75N12To103.extend
  · exact Ext10M75N13To103.extend
  · exact Ext10M75N14To103.extend
  · exact Ext10M75N15To103.extend
  · exact Ext10M75N16To103.extend
  · exact Ext10M75N17To103.extend
  · exact Ext10M75N18To103.extend
  · exact Ext10M75N19To103.extend

theorem eleven_sharp_bound {V : Type*} [DecidableEq V] : Bound V 11 102 := by
  apply transport_bound
  intro F h
  let g := Fin.valEmbedding (n:=11)
  have whole : univ.map g = range 11 := by decide
  have h' := mapped_valid h g
  rw [whole] at h'
  have upper : F.card ≤ 103 := delete_bound ten_sharp_bound (by decide) _ _ (by decide) h
  by_contra! bad
  have sz : (F.map (mapEmbedding g).toEmbedding).card=103 := by rw [card_map]; omega
  obtain ⟨T,impossible,_⟩ := no_eleven_103 _ h' sz
  exact List.not_mem_nil impossible

set_option maxRecDepth 500000
set_option maxHeartbeats 0
theorem sharp_eleven : (∀ F : Finset (Finset (Fin 11)), Valid univ F → F.card ≤ 102) ∧
    ∃ F : Finset (Finset (Fin 11)), Valid univ F ∧ F.card=102 :=
  ⟨fun F => eleven_sharp_bound univ F (by decide), balancedFamily 11, cyclic_valid _, by decide +kernel⟩
theorem eleven_density {V : Type*} [DecidableEq V] {n : ℕ} (hn : 11 ≤ n) :
    Bound V n (34*n.choose 3/55) :=
  propagate_density (s:=11) (by decide) (by decide) eleven_sharp_bound hn
theorem sharp_twelve : (∀ F : Finset (Finset (Fin 12)), Valid univ F → F.card ≤ 136) ∧
    ∃ F : Finset (Finset (Fin 12)), Valid univ F ∧ F.card=136 :=
  ⟨fun F => twelve_from_eleven eleven_sharp_bound univ F (by decide), balancedFamily 12,witness_twelve⟩

#print axioms sharp_twelve
#print axioms sharp_eleven
#print axioms eleven_density
end Tetrahedron

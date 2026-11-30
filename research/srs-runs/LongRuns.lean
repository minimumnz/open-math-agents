import Rows

namespace OMA.SRSLongRuns
open OMA.SRSChecks OMA.S_oeis_a395533

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem even_202521677123 : Even (parts 202521677123) := by
  apply Nat.not_odd_iff_even.mp
  rw [parts_odd_iff (by decide)]
  apply not_not.mpr
  rw [certifiedRow_correct [2, 202521677123] _ (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num) (by decide)]
  decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem even_202521677140 : Even (parts 202521677140) := by
  apply Nat.not_odd_iff_even.mp
  rw [parts_odd_iff (by decide)]
  apply not_not.mpr
  rw [certifiedRow_correct [2, 2, 2, 5, 10126083857] _ (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide)]
  decide +kernel

theorem start_16 : IsStart 16 202521677124 := by
  refine ⟨by decide, ?_, Or.inr even_202521677123, even_202521677140⟩
  intro i hi
  apply (middle_pair _ (by omega)).mpr
  interval_cases i
  · exact ⟨344972, 587067, by decide⟩
  · exact ⟨327025, 619285, by decide⟩
  · exact ⟨424322, 477283, by decide⟩
  · exact ⟨440099, 460173, by decide⟩
  · exact ⟨403658, 501716, by decide⟩
  · exact ⟨409831, 494159, by decide⟩
  · exact ⟨380687, 531990, by decide⟩
  · exact ⟨319247, 634373, by decide⟩
  · exact ⟨323116, 626777, by decide⟩
  · exact ⟨377679, 536227, by decide⟩
  · exact ⟨318542, 635777, by decide⟩
  · exact ⟨407599, 496865, by decide⟩
  · exact ⟨363067, 557808, by decide⟩
  · exact ⟨411463, 492199, by decide⟩
  · exact ⟨448897, 451154, by decide⟩
  · exact ⟨422361, 479499, by decide⟩

end OMA.SRSLongRuns

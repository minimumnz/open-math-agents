import PrimitiveCounts

open OMA.S_oeis_a333457 MoranMinima
namespace MoranMinima
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem witness_37 : moranDivCount 2510300520 = 37 := by
  rw [pair_count 2510300520 55 6 109 3 {2, 3, 5, 7, 13, 19, 37, 109} (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem witness_38 : moranDivCount 2924845560 = 38 := by
  rw [pair_count 2924845560 55 6 127 3 {2, 3, 5, 7, 13, 19, 37, 127} (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem witness_39 : moranDivCount 5020601040 = 39 := by
  rw [pair_count 5020601040 55 6 109 4 {2, 3, 5, 7, 13, 19, 37, 109} (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem witness_40 : moranDivCount 7507871280 = 40 := by
  rw [pair_count 7507871280 55 6 163 4 {2, 3, 5, 7, 13, 19, 37, 163} (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem witness_41 : moranDivCount 15061803120 = 41 := by
  rw [pair_count 15061803120 55 6 109 4 {2, 3, 5, 7, 13, 19, 37, 109} (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem witness_42 : moranDivCount 22523613840 = 42 := by
  rw [pair_count 22523613840 55 6 163 4 {2, 3, 5, 7, 13, 19, 37, 163} (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem witness_43 : moranDivCount 42421775760 = 43 := by
  rw [pair_count 42421775760 55 6 307 4 {2, 3, 5, 7, 13, 19, 37, 307} (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem witness_44 : moranDivCount 82586584080 = 44 := by
  rw [pair_count 82586584080 55 6 163 4 {2, 3, 5, 7, 11, 13, 19, 37, 163} (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem witness_45 : moranDivCount 165679834320 = 45 := by
  rw [pair_count 165679834320 55 6 109 4 {2, 3, 5, 7, 11, 13, 19, 37, 109} (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem witness_46 : moranDivCount 247759752240 = 46 := by
  rw [pair_count 247759752240 55 6 163 4 {2, 3, 5, 7, 11, 13, 19, 37, 163} (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem witness_47 : moranDivCount 466639533360 = 47 := by
  rw [pair_count 466639533360 55 6 307 4 {2, 3, 5, 7, 11, 13, 19, 37, 307} (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem witness_48 : moranDivCount 818357969520 = 48 := by
  rw [pair_count 818357969520 55 6 163 4 {2, 3, 5, 7, 13, 19, 37, 109, 163} (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

end MoranMinima

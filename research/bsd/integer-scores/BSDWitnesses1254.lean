import BSDRankWitnessCount

/-! Explicit rational points with pairwise distinct two-descent images. -/
namespace BSDWitnesses1254
open BSDRankSampling BSDRankWitnessCount

private def x (i : Fin 17) : ℚ :=
  (#[-98, -171, -198, -363,
    -528, -912, 1650, -2166/25,
    3078, -3762/3721, -3971/225, 4332,
    -4598/9, 6897/4, 7942, 9196,
    11913/4] : Array ℚ)[i.val]!

private def y (i : Fin 17) : ℚ :=
  (#[12376, 16245, 17424, 22869,
    26136, 25992, 43560, 1455552/125,
    155952, 286197912/226981, 17778167/3375, 272916,
    698896/27, 393129/8, 698896, 873620,
    1179387/8] : Array ℚ)[i.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : 3 ≤ Module.finrank ℤ (congruentCurve 1254).Point := by
  have h := card_bound 1254 x y (by decide +kernel)
  by_contra! hl
  have hh := Nat.pow_le_pow_right (by decide : 0<2) (show Module.finrank ℤ (congruentCurve 1254).Point ≤ 2 by omega)
  omega

end BSDWitnesses1254

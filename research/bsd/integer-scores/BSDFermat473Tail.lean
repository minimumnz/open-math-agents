import BSDMomentBlocks
import BSDFermatSignedExamples

/-! A rational enclosure for the total negative contribution to the cubic
Mellin integral of the Fermat twist by 473. Block bounds are rounded upward. -/
namespace BSDFermat473Tail
open BSDSecondCertificate BSDMomentBlocks BSDFermatSignedExamples BSDFermatTwistTheta

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def remainder (j : ℕ) : ℚ :=
  ((#[22885517, 2888813, 1986765, 1519892, 1124672, 952126, 1011029, 922150,
      955542, 940356, 930280, 974117, 1039311, 1073067, 1163109, 1243289,
      1317606, 1389320, 1497704, 1594939, 1717021, 1828545, 1965595, 2124043,
      2288518, 2478847, 2689410, 2908565, 3135816, 3399749, 3681171, 3975823,
      4306727, 4650249, 5039130, 5462808, 5921879, 6421341, 6962547, 7547678,
      8182178, 8865057, 9617736, 10433313, 11314267, 12271774, 13305100, 14429910,
      15652691, 16977842, 18416684, 19976396, 21668637, 23503172, 25498197, 27658048,
      30001729, 32547247, 35311952, 38307786, 41559776, 45084370, 48914033, 53065099,
      57568360] : Array ℕ)[j]! : ℚ) / 100000000

private def test (i : Fin 64) : Prop :=
  block (table 473 53) (392/393) (i.val*32) 32 +
    (392/393:ℚ)^32*remainder (i.val+1) ≤ remainder i.val

private instance (i : Fin 64) : Decidable (test i) := by unfold test; infer_instance

private theorem steps : ∀ i : Fin 64, test i := by decide +kernel

theorem upper : majorant (c 473) (392/393) 2048 < 23/100 := by
  have he : majorant (c 473) (392/393) 2048 = majorant (table 473 53) (392/393) 2048 := by
    unfold majorant
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    rw [table_correct (by have := Finset.mem_range.mp hn; omega)]
  rw [he]
  have hu := BSDMomentBlocks.bound (table 473 53) (392/393) 32 64 remainder (by norm_num) steps (by decide +kernel)
  exact hu.trans_lt (by decide +kernel : remainder 0 < 23/100)

end BSDFermat473Tail

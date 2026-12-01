import BSDFermatGenericCover
import BSDFermatSeparatedCoordinates

/-! A rational specialization of the genus-four pencil at which the
Mordell–Weil rank increases to three on the three-isogenous companion. -/
namespace BSDFermat473Rank
open BSDFermatGenericCover BSDFermatSeparatedCoordinates BSDFermatIdealKummer
open BSDFermatTwistParity BSDFermatLocalRankBound

abbrev d : ℕ := 473

theorem specialization : cover (-1/3:ℚ)=(2/27:ℚ)^2*(-3*d) := by norm_num [cover,d]

private def points : Fin 8 → ℚ×ℚ := ![
  (24352/9, -3959236/27),
  (-7568/9, 894916/27),
  (-688, 36980),
  (34529/16, -6935599/64),
  (-88, 41140),
  (51041/49, -18225593/343),
  (185416/225, -160189964/3375),
  (1721032/729, 2398663324/19683)]

private def moduli : Fin 8 → Fin 8 → ℕ := ![
  ![0, 16, 4, 4, 4, 4, 30, 16],
  ![0, 0, 4, 4, 4, 4, 16, 30],
  ![0, 0, 0, 16, 30, 16, 4, 4],
  ![0, 0, 0, 0, 16, 30, 4, 4],
  ![0, 0, 0, 0, 0, 16, 4, 4],
  ![0, 0, 0, 0, 0, 0, 4, 4],
  ![0, 0, 0, 0, 0, 0, 0, 16],
  ![0, 0, 0, 0, 0, 0, 0, 0]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rank : Module.finrank ℤ (E (d:ℤ)).Point=3 := by
  have lo := lower (D:=(d:ℤ)) (by decide) points moduli (by decide +kernel) (by decide +kernel)
  have sf : Squarefree d := by decide +kernel
  have hi := rank_bound (D:=(d:ℤ)) (by decide) sf
  have lim : BSDFermatLocalRankBound.bound d=8 := by decide +kernel
  change 2^Module.finrank ℤ (model (d:ℤ)).Point≤BSDFermatLocalRankBound.bound d at hi
  rw [lim] at hi
  have eq := (Nat.pow_right_injective (by decide : 2≤2)) (show 2^Module.finrank ℤ (model (d:ℤ)).Point=2^3 from le_antisymm hi lo)
  have em : E (d:ℤ)=model (d:ℤ) := by norm_num [E,model,d]
  rw [em]; exact eq

end BSDFermat473Rank

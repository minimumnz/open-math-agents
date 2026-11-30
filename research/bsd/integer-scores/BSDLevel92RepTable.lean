import BSDLevel92Coordinate

/-! Literal binary representation counts for the level-92 Sturm calculation. -/
namespace BSDLevel92RepTable
open BSDOddThetaCoefficients BSDLevel92Theta BSDBinaryDissection

def entry (a : Array ℤ) (n : ℕ) : ℤ := a[n]?.getD 0

def u : Array ℤ := #[1,0,2,2,2,0,2,0,2,2,0,0,4,2,0,0,4,0,4,0,0,0,0,0,6,0,2,2,0,2,0,2,4,0,0,0,6,0,0,2,0,2,0,0,0,0,2,2,6,0,2,0,4,0,6,0,0,0,2,0,0,0,2,0,4,0,0,0,0,2,0,2,8,2,0,2,0,0,6,0,0,4,2,0,0,0,0,2,0,0,0,0,2,2,2,0,8,0,2]

def v : Array ℤ := #[1,2,0,0,2,0,4,0,4,2,0,0,4,0,0,0,2,0,4,0,0,0,0,2,4,2,4,4,0,0,0,0,4,0,0,0,6,0,0,4,0,0,0,0,0,0,0,0,8,2,0,0,4,0,4,0,0,0,4,4,0,0,4,0,6,0,0,0,0,0,0,0,8,0,0,0,0,0,4,0,0,2,4,0,0,0,0,4,0,0,0,0,2,4,4,0,8,0,0]

def u2 : Array ℤ := #[1,0,0,0,2,0,2,0,2,0,0,0,2,0,0,0,2,0,2,0,0,0,0,0,4,0,2,0,0,0,0,0,4,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,2,0,2,0,0,0,2,0,0,0,2,0,4,0,0,0,0,0,0,0,6,0,0,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,2,0,6,0,0]

def v2 : Array ℤ := #[1,0,2,0,0,0,0,0,2,0,0,0,4,0,0,0,4,0,2,0,0,0,0,0,4,0,0,0,0,0,0,0,2,0,0,0,4,0,0,0,0,0,0,0,0,0,2,0,4,0,2,0,4,0,4,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,6,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,2]

def u4 : Array ℤ := #[1,0,0,0,0,0,0,0,2,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0]

def v4 : Array ℤ := #[1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,4,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,4,0,0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem u_values (n : Fin 99) : r U n.val=entry u n.val := by
  have table : ∀ i : Fin 99, r U i.val=entry u i.val := by decide +kernel
  exact table n

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem v_values (n : Fin 99) : r V n.val=entry v n.val := by
  have table : ∀ i : Fin 99, r V i.val=entry v i.val := by decide +kernel
  exact table n

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem u2_values (n : Fin 99) : r (twice U) n.val=entry u2 n.val := by
  have table : ∀ i : Fin 99, r (twice U) i.val=entry u2 i.val := by decide +kernel
  exact table n

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem v2_values (n : Fin 99) : r (twice V) n.val=entry v2 n.val := by
  have table : ∀ i : Fin 99, r (twice V) i.val=entry v2 i.val := by decide +kernel
  exact table n

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem u4_values (n : Fin 99) : r (four U) n.val=entry u4 n.val := by
  have table : ∀ i : Fin 99, r (four U) i.val=entry u4 i.val := by decide +kernel
  exact table n

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem v4_values (n : Fin 99) : r (four V) n.val=entry v4 n.val := by
  have table : ∀ i : Fin 99, r (four V) i.val=entry v4 i.val := by decide +kernel
  exact table n

end BSDLevel92RepTable

import Models
import Link8Type2

namespace Tetrahedron.Link8Type2
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := []
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 9 (addLink 8 base8_2) classes9 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 9) F) (size : F.card=54)
    (base : deleteAt F 8=base8_2) : ∃ T∈classes9, isCopy 9 F T := by
  apply extension_table (oldCount:=36) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link8Type2

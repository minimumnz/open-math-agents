import Models
import Link7Type2

namespace Tetrahedron.Link7Type2
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := []
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 8 (addLink 7 base7_2) classes8 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 8) F) (size : F.card=36)
    (base : deleteAt F 7=base7_2) : ∃ T∈classes8, isCopy 8 F T := by
  apply extension_table (oldCount:=23) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link7Type2

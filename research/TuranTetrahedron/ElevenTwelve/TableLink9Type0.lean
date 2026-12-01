import Models
import Link9Type0

namespace Tetrahedron.Link9Type0
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := []
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 10 (addLink 9 base9_0) classes10 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 10) F) (size : F.card=76)
    (base : deleteAt F 9=base9_0) : ∃ T∈classes10, isCopy 10 F T := by
  apply extension_table (oldCount:=54) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link9Type0

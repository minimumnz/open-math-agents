import Models
import Link7Type0

namespace Tetrahedron.Link7Type0
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := [({3,10,17,18,24,33,40,68},[]),({3,10,17,18,24,36,68,96},[]),({3,12,17,18,33,40,68,72},[]),({5,10,18,24,33,40,65,68},[(0,3)]),({6,9,20,34,36,48,65,72},[])]
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 8 (addLink 7 base7_0) classes8 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 8) F) (size : F.card=36)
    (base : deleteAt F 7=base7_0) : ∃ T∈classes8, isCopy 8 F T := by
  apply extension_table (oldCount:=23) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link7Type0

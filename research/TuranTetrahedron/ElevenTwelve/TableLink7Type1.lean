import Models
import Link7Type1

namespace Tetrahedron.Link7Type1
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def rows : Rows := [({3,6,10,17,18,24,36,96},[(2,6),(4,7)]),({3,6,17,24,34,36,66,96},[(0,6),(2,0),(3,2),(4,5),(4,7)]),({3,10,17,18,24,33,40,68},[(1,2),(3,7),(4,6)]),({3,10,17,18,24,36,66,96},[(4,7)]),({3,10,17,18,24,36,68,96},[]),({3,12,17,18,33,40,68,72},[(1,2),(3,7),(4,6)]),({5,10,18,24,33,40,65,68},[(0,7),(1,2),(3,0),(4,6)]),({6,9,17,24,34,36,66,96},[(0,1),(0,2),(3,4),(3,5),(6,7)]),({6,10,17,24,34,36,66,96},[(0,2),(3,6),(4,5),(4,7)])]
private theorem listed : outcomes=rows.map Prod.fst := by decide +kernel
private theorem renames : tableValid 8 (addLink 7 base7_1) classes8 rows := by unfold tableValid; decide +kernel
theorem extend (F : Family) (h : Valid (range 8) F) (size : F.card=36)
    (base : deleteAt F 7=base7_1) : ∃ T∈classes8, isCopy 8 F T := by
  apply extension_table (oldCount:=23) h size base (by decide) (by decide) enumerate _ listed renames
  decide +kernel
end Tetrahedron.Link7Type1

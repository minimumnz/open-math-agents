import SixteenPairs

namespace Tetrahedron
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 500000

theorem sixteen_attained : Valid univ (balancedFamily 16) ∧ (balancedFamily 16).card=335 :=
  ⟨cyclic_valid _,by decide +kernel⟩
theorem seventeen_attained : Valid univ (balancedFamily 17) ∧ (balancedFamily 17).card=405 :=
  ⟨cyclic_valid _,by decide +kernel⟩
theorem eighteen_attained : Valid univ (balancedFamily 18) ∧ (balancedFamily 18).card=486 :=
  ⟨cyclic_valid _,by decide +kernel⟩

variable {V : Type*} [DecidableEq V]
theorem seventeen_from_sixteen (upper : Bound V 16 335) : Bound V 17 406 :=
  delete_bound upper (by decide)
theorem eighteen_from_sixteen (upper : Bound V 16 335) : Bound V 18 487 :=
  delete_bound (seventeen_from_sixteen upper) (by decide)
theorem eighteen_from_seventeen (upper : Bound V 17 405) : Bound V 18 486 :=
  delete_bound upper (by decide)
theorem density_from_sixteen (upper : Bound V 16 335) {n : ℕ} (hn : 16 ≤ n) :
    Bound V n (67*n.choose 3/112) :=
  propagate_density (s:=16) (by decide) (by decide) upper hn

#print axioms sixteen_attained
#print axioms seventeen_attained
#print axioms eighteen_attained
#print axioms eighteen_from_sixteen
#print axioms eighteen_from_seventeen
#print axioms density_from_sixteen
end Tetrahedron

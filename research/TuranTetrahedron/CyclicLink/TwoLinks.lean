import Mathlib

namespace CyclicLinkBound
/-- Half the quadratic defect of a pattern-I link pays its shortfall in the
two selected group sizes. The doubled form avoids division. -/
theorem quadratic_defect (z : ℤ) : 2*max 0 z ≤ z*(z+1) := by
  by_cases h : 0≤z
  · rw [max_eq_right h]
    by_cases u : z=0
    · simp [u]
    · nlinarith [mul_nonneg h (show 0≤z-1 by omega)]
  · rw [max_eq_left (by omega)]
    simpa using mul_nonneg_of_nonpos_of_nonpos (show z ≤ 0 by omega) (show z+1 ≤ 0 by omega)

/-- Sizes of the three complete bipartite graphs used in the matching.
u supplies B--C, v supplies A--C, and w supplies A--B. -/
theorem matching_budget (k a b d e h : ℕ) (ak : a≤k) (bk : b≤k) (dk : d≤k)
    (ek : e≤k) (overlap : b+d≤k+h) :
    let u := min (k-d) e
    let v := min a (k-u)
    let w := min (k-a) h
    k ≤ u+v+w+(k-(a+b))+(k-(d+e)) := by
  dsimp
  omega

/-- Deduct changes from the two links separately. A matching edge with both
endpoints selected requires a deletion in at least one link. -/
theorem two_link_count (k base m r s p dx dy l1 l2 : ℕ)
    (matchSize : k ≤ m+r+s) (independent : p+m ≤ 3*k+dx+dy)
    (first : l1+dx+r ≤ base) (second : l2+dy+s ≤ base) :
    l1+l2+p ≤ 2*base+2*k := by omega

#print axioms quadratic_defect
#print axioms matching_budget
#print axioms two_link_count
end CyclicLinkBound

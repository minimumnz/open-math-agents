import BSDDiscriminant23Generator

/-! Splitting of the sextic generator modulo an odd, unramified prime. -/
namespace BSDDiscriminant23Local
open BSDDiscriminant23Generator

theorem ratio_root {R : Type*} [CommRing R] (t y : R) (ht : t^3-t-1=0) (hy : y^2+t*y+t^2-1=0) :
    sextic (t^2*y)=0 := by
  unfold sextic
  linear_combination ((5)*t^4+(5)*t^6*y^1+(-5)*t^7+(5)*t^8+(5)*t^8*y^2+(-5)*t^9*y^1+(3)*t^10*y^1+(3)*t^10*y^3+(-6)*t^11+(-3)*t^11*y^2+(1)*t^12+(1)*t^12*y^2+(1)*t^12*y^4+(3)*t^13+(-2)*t^13*y^1+(-1)*t^13*y^3+(1)*t^14+(1)*t^15*y^1+(-1)*t^16)*hy + ((-1)+(1)*t^1+(-1)*t^2+(-3)*t^2*y^1+(3)*t^3*y^1+(-4)*t^4+(-3)*t^4*y^1+(3)*t^5+(5)*t^5*y^1+(2)*t^6+(-7)*t^6*y^1+(-1)*t^7+(4)*t^7*y^1+(-1)*t^8+(1)*t^8*y^1+(-2)*t^9+(2)*t^9*y^1+(6)*t^10+(-1)*t^10*y^1+(-1)*t^11+(-3)*t^11*y^1+(-2)*t^12+(2)*t^12*y^1+(-1)*t^13+(1)*t^15)*ht

theorem root_iff (p : ℕ) [Fact p.Prime] (h2 : p≠2) (h23 : p≠23) :
    (∃ z : ZMod p, sextic z=0) ↔ IsSquare (-23:ZMod p) ∧ ∃ t : ZMod p, t^3-t-1=0 := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨⟨2*quadRoot z-1,?_⟩,cubicRoot z,cubic_eq z h⟩
    linear_combination -4*quadratic_eq z h
  · rintro ⟨⟨s,hs⟩,t,ht⟩
    have nz (n : ℕ) (hn : n.Prime) (away : p≠n) : (n:ZMod p)≠0 := fun h ↦
      away ((Nat.prime_dvd_prime_iff_eq Fact.out hn).mp ((ZMod.natCast_eq_zero_iff n p).mp h))
    have two : (2:ZMod p)≠0 := nz 2 (by decide) h2
    have other : (23:ZMod p)≠0 := nz 23 (by decide) h23
    have d : (3*t^2-1)^2*(4-3*t^2)= -23 := by
      linear_combination (-27*t^3+27*t-27)*ht
    have ne : 3*t^2-1≠0 := by intro e; rw [e] at d; simp [other] at d
    let c := s/(3*t^2-1)
    have cs : c^2=4-3*t^2 := by
      dsimp [c]; field_simp [ne]; linear_combination -hs-d
    let y := (c-t)/2
    refine ⟨t^2*y,ratio_root t y ht ?_⟩
    dsimp [y]; field_simp; linear_combination cs

end BSDDiscriminant23Local

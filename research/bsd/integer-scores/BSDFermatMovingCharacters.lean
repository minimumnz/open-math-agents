import BSDFermatMovingTable

/-! The square classes of the sextic generators at the moving cubic prime.
At the two nondistinguished roots the first two classes acquire a minus sign. -/
namespace BSDFermatMovingCharacters
open BSDFermatMovingFactors

def value₀ {K : Type*} [CommRing K] (s v x : K) :=
  s^2+3*s*v-27*v^2-3*s*v*x+(3*s*v+27*v^2)*x^2
def value₁ {K : Type*} [CommRing K] (s v x : K) :=
  s^2+3*s*v+27*v^2+(6*s*v+27*v^2)*x+3*s*v*x^2
def value₂ {K : Type*} [CommRing K] (s v x : K) :=
  s^2+3*s*v+27*v^2+(-3*s*v+27*v^2)*x-6*s*v*x^2

theorem product {K : Type*} [Field K] (s v : K) {x : K} (hx : x^3=2) :
    value₀ s v x * value₁ s v x * value₂ s v x = sextic s v := by
  unfold value₀ value₁ value₂ sextic
  grind

theorem distinguished {K : Type*} [Field K] (h3 : (3:K)≠0) {s v : K} (hv : v≠0)
    (h : cubic s v=0) : ∃ r : K, r^3=2 ∧ s=3*v*(1-r+r^2) := by
  let t := s/v
  have ht : cubic t 1=0 := by
    unfold cubic t; field_simp [hv]; linear_combination (norm := (unfold cubic; ring)) h
  let r := root t
  have h243 : (243:K)≠0 := by rw [show (243:K)=3^5 by norm_num]; exact pow_ne_zero _ h3
  have hc : r^3=2 := by
    unfold r root; rw [div_pow,div_eq_iff (pow_ne_zero _ h243)]
    linear_combination (norm := (ring)) sextic t 1 * ht + (BSDFermatMovingFactors.factorization t 1)
  have ratio : t=3*(1-r+r^2) := by
    unfold r root; field_simp [h243]
    linear_combination (norm := (unfold cubic; ring)) (-3*t^3-27*t^2+729)*ht
  exact ⟨r,hc,by calc
    s=t*v := (div_mul_cancel₀ s hv).symm
    _=_ := by rw [ratio]; ring⟩

private theorem strip_square {K : Type*} [Field K] {a b w : K} (nz : a≠0)
    (eq : a=b*w^2) : IsSquare a ↔ IsSquare b := by
  have wn : w≠0 := by rintro rfl; simp_all
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z/w,?_⟩
    field_simp [wn]; linear_combination hz-eq
  · rintro ⟨z,rfl⟩
    exact ⟨z*w,by rw [eq]; ring⟩

/-- The effect of all three generators on the quadratic-residue tests at the cubic
prime is given by the unit x−1 and the sign at the nondistinguished roots. -/
theorem classes {K : Type*} [Field K] [DecidableEq K] {s v r x : K}
    (h3 : (3:K)≠0) (hv : v≠0) (hr : r^3=2) (hx : x^3=2) (hs : s=3*v*(1-r+r^2)) :
    let S := sextic s v
    let u := (if x=r then 1 else -1)*(x-1)
    (IsSquare (S*value₀ s v x) ↔ IsSquare u) ∧
    (IsSquare (S*value₁ s v x) ↔ IsSquare u) ∧ IsSquare (S*value₂ s v x) := by
  dsimp only
  have rel : sextic s v=177147*v^6*(1-r+r^2) := by rw [hs]; unfold sextic; grind
  have del : (1-r+r^2)*(1+r)=3 := by linear_combination hr
  have dn : 1-r+r^2≠0 := by intro h; rw [h,zero_mul] at del; exact h3 del.symm
  have sn : sextic s v≠0 := by rw [rel,show (177147:K)=3^11 by norm_num]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ hv)) dn
  have prod := product s v hx
  have n0 : value₀ s v x≠0 := by intro h; simp [h] at prod; exact sn prod.symm
  have n1 : value₁ s v x≠0 := by intro h; simp [h] at prod; exact sn prod.symm
  by_cases xe : x=r
  · subst x
    refine ⟨strip_square (mul_ne_zero sn n0) (w:=6561*v^4) ?_,
      strip_square (mul_ne_zero sn n1) (w:=2187*v^4*(r+1)^2) ?_,
      ⟨2187*v^4*(r^2-r+1),?_⟩⟩ <;> rw [rel,hs] <;> simp only [value₀,value₁,value₂] <;> grind
  · simp only [if_neg xe,neg_one_mul]
    have other : x^2+x*r+r^2=0 := (mul_eq_zero.mp
      (show (x-r)*(x^2+x*r+r^2)=0 by linear_combination hx-hr)).resolve_left (sub_ne_zero.mpr xe)
    refine ⟨strip_square (mul_ne_zero sn n0) (w:=2187*v^4*(-1+r^2-2*x+r*x)) ?_,
      strip_square (mul_ne_zero sn n1) (w:=2187*v^4*(3+r-2*r^2+2*x-r*x)) ?_,
      ⟨2187*v^4*(1+r-x+r^2*x),?_⟩⟩ <;> rw [rel,hs] <;> simp only [value₀,value₁,value₂]
    · linear_combination 177147*v^8*((27*r^2 - 108*r + 108)*x + (9*r^4 + 9*r^3 + 27*r^2 - 99*r + 36))*other + 177147*v^8*((-9*r^2 - 18*r + 45)*x + (-36*r^2 + 9*r + 18))*hr
    · linear_combination 177147*v^8*((27*r^2 - 108*r + 108)*x + (9*r^4 + 63*r^3 - 162*r^2 - 72*r + 225))*other + 177147*v^8*((-9*r^2 + 36*r + 18)*x + (-90*r^2 + 117*r + 99))*hr
    · linear_combination 177147*v^8*((-45*r^4 + 36*r^3 + 36*r - 45))*other + 177147*v^8*((45*r^2 - 45*r - 36)*x + (54*r^3 - 63*r^2 + 63*r - 9))*hr


end BSDFermatMovingCharacters

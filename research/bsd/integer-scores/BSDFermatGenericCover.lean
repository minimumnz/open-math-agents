import BSDFermatShiftedPencil

/-! A common genus-four double cover for the two rational parametrizations.
The two maps below land on the constant Fermat curve and its three-isogenous
partner. The differential numerators are computed in the polynomial ring. -/
namespace BSDFermatGenericCover
open Polynomial

def cover {R : Type*} [CommRing R] (t : R) := 6*((3*t^3+1)^3-2)

def twist {R : Type*} [CommRing R] (s v : R) := 2*v*((s^3+243*v^3)^3-2*243^3*v^9)

theorem homogeneous {R : Type*} [CommRing R] (t v : R) :
    twist (9*v*t) v=(2187*v^5)^2*cover t := by unfold twist cover; ring

theorem common_parameter {K : Type*} [Field K] [CharZero K] (s : K) {v : K} (hv : v≠0) :
    twist s v=(2187*v^5)^2*cover (s/(9*v)) := by
  have e : 9*v*(s/(9*v))=s := by field_simp
  simpa only [e] using (homogeneous (s/(9*v)) v)

theorem same_specializations {R : Type*} [CommRing R] (v : R) :
    BSDFermatShiftedPencil.D (7*v)=7^10*BSDFermatPolynomialTwists.D v := by
  unfold BSDFermatShiftedPencil.D BSDFermatShiftedPencil.f BSDFermatShiftedPencil.s
    BSDFermatPolynomialTwists.D BSDFermatPolynomialTwists.F BSDFermatPolynomialTwists.s
  ring

theorem normalized_parameter {K : Type*} [Field K] [CharZero K] {a v : K}
    (ha : a≠0) (hv : v≠0) :
    let t := (12*v-a)/(9*v)
    12-9*t≠0 ∧ a/(12-9*t)=v := by
  dsimp
  have e : 12-9*((12*v-a)/(9*v))=a/v := by field_simp; ring
  rw [e]
  exact ⟨div_ne_zero ha hv,by field_simp⟩

theorem nonsingular {K : Type*} [Field K] (h2 : (2:K)≠0) (h3 : (3:K)≠0) (t : K) :
    cover t ≠ 0 ∨ 162*t^2*(3*t^3+1)^2 ≠ 0 := by
  have h6 : (6:K)≠0 := by rw [show (6:K)=2*3 by norm_num]; exact mul_ne_zero h2 h3
  have h162 : (162:K)≠0 := by rw [show (162:K)=2*3^4 by norm_num]; exact mul_ne_zero h2 (pow_ne_zero _ h3)
  by_cases ht : t=0
  · left; rw [ht,show cover (0:K)= -6 by unfold cover; ring]; exact neg_ne_zero.mpr h6
  by_cases hu : 3*t^3+1=0
  · left; rw [cover,hu]; simpa using mul_ne_zero h6 (neg_ne_zero.mpr h2)
  · exact Or.inr (mul_ne_zero (mul_ne_zero h162 (pow_ne_zero _ ht)) (pow_ne_zero _ hu))

def xOne {K : Type*} [Field K] (t : K) := 2*(3*t^3-1)/(3*t^2)
def yOne {K : Type*} [Field K] (t w : K) := 2*w/(9*t^3)
def xTwo {R : Type*} [CommRing R] (t : R) := 6*(3*t^3+1)
def yTwo {R : Type*} [CommRing R] (w : R) := 6*w

theorem maps {K : Type*} [Field K] [CharZero K] {t w : K} (ht : t≠0) (hw : w^2=cover t) :
    (yOne t w)^2=(xOne t)^3+16 ∧ (yTwo w)^2=(xTwo t)^3-432 := by
  unfold cover at hw
  constructor
  · unfold xOne yOne
    field_simp
    linear_combination (norm := ring_nf) 108*hw
  · unfold xTwo yTwo
    linear_combination 36*hw

theorem rotation {K : Type*} [Field K] {z : K} (hz : z^3=1) (t w : K) :
    cover (z*t)=cover t ∧ xOne (z*t)=z*xOne t ∧ yOne (z*t) w=yOne t w ∧ xTwo (z*t)=xTwo t := by
  have h0 : z≠0 := by intro h; simp [h] at hz
  have e : z^2*z=1 := by rw [←pow_succ,hz]
  have inv : (z^2)⁻¹=z := inv_eq_of_mul_eq_one_right e
  simp [cover,xOne,yOne,xTwo,mul_pow,hz,div_eq_mul_inv,inv]
  ring

/-- Cleared quotient rule for the pullbacks of dx/(2y).
After multiplication by 2w the two differential coefficients are
9t³+6 and 9t² respectively. -/
theorem differential_numerators :
    let A : ℚ[X] := 2*(3*X^3-1)
    let B : ℚ[X] := 3*X^2
    ((derivative A*B-A*derivative B)*(9*X^3))=2*B^2*(9*X^3+6) ∧
      derivative (6*(3*X^3+1) : ℚ[X])=6*(9*X^2) := by
  dsimp
  constructor <;> simp [derivative_mul,derivative_sub,derivative_add,derivative_pow,derivative_ofNat, map_ofNat] <;> ring

theorem independent_differentials {K : Type*} [Field K] [CharZero K] {a b : K}
    (h : C a*(9*X^3+6)+C b*(9*X^2)=(0:K[X])) : a=0 ∧ b=0 := by
  have h0 := congrArg (eval (0:K)) h
  have ha : a=0 := by simpa using h0
  have h1 := congrArg (eval (1:K)) h
  simpa [ha] using And.intro ha h1

end BSDFermatGenericCover

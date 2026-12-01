import BSDFermatPolynomialSupport

/-! The two factors of the degree-nine Fermat pencil and explicit roots of
the pure cubic at prime divisors of its sextic factor. -/
namespace BSDFermatMovingFactors
open BSDFermatPolynomialTwists

def cubic {R : Type*} [CommRing R] (s v : R) := s^3-9*s^2*v+81*s*v^2-243*v^3
def sextic {R : Type*} [CommRing R] (s v : R) :=
  s^6+9*s^5*v+243*s^3*v^3+4374*s^2*v^4+19683*s*v^5+59049*v^6

theorem factorization {R : Type*} [CommRing R] (s v : R) :
    (s^3+243*v^3)^3-2*243^3*v^9=cubic s v*sextic s v := by
  unfold cubic sextic
  ring

theorem pencil (v : ℤ) : F v = cubic (s v) v * sextic (s v) v := factorization ..

/-- The distinguished cube root and a primitive cube root of unity at a
divisor of the sextic. Only the parameter ratio s/v enters the formulas. -/
def root {K : Type*} [Field K] (t : K) := (t^3+243)/243
def unity {K : Type*} [Field K] (t : K) := t*(t^3+486)/2187

theorem split_data {K : Type*} [Field K] {t : K} (h3 : (3:K) ≠ 0) (h : sextic t 1=0) :
    (root t)^3=2 ∧ (unity t)^2+unity t+1=0 := by
  have a : (243:K) ≠ 0 := by rw [show (243:K)=3^5 by norm_num]; exact pow_ne_zero _ h3
  have b : (2187:K) ≠ 0 := by rw [show (2187:K)=3^7 by norm_num]; exact pow_ne_zero _ h3
  constructor
  · unfold root
    rw [div_pow,div_eq_iff (pow_ne_zero 3 a)]
    linear_combination (norm := (unfold sextic; ring)) cubic t 1*h + (factorization t 1)
  · unfold unity
    field_simp [b]
    linear_combination (norm := (unfold sextic; ring)) (t^2-9*t+81)*h

/-- The sextic parameter recovers the linear relation between the two roots. -/
theorem coordinate {K : Type*} [Field K] {t : K} (h3 : (3:K)≠0) (hr : (root t)^3=2) :
    t=3*unity t*(1-root t+(root t)^2) := by
  have n9 : (9:K)≠0 := by rw [show (9:K)=3^2 by norm_num]; exact pow_ne_zero _ h3
  have na : (243:K)≠0 := by rw [show (243:K)=3^5 by norm_num]; exact pow_ne_zero _ h3
  have nb : (2187:K)≠0 := by rw [show (2187:K)=3^7 by norm_num]; exact pow_ne_zero _ h3
  have eq : unity t=t*(1+root t)/9 := by unfold unity root; field_simp [n9,na,nb]; ring
  rw [eq]
  field_simp [n9]
  linear_combination -3*t*hr

theorem normalize {K : Type*} [Field K] {s v : K} (hv : v ≠ 0) (hs : sextic s v=0) :
    sextic (s/v) 1=0 := by
  unfold sextic at hs ⊢
  field_simp [hv]
  linear_combination hs

theorem all_roots {K : Type*} [Field K] {r e : K} (hr : r^3=2) (he : e^2+e+1=0) :
    (r*e)^3=2 ∧ (r*e^2)^3=2 ∧ ∀ x : K, x^3=2 → x=r ∨ x=r*e ∨ x=r*e^2 := by
  have ec : e^3=1 := by linear_combination (e-1)*he
  have a : (r*e)^3=2 := by rw [mul_pow,hr,ec,mul_one]
  have b : (r*e^2)^3=2 := by rw [mul_pow,←pow_mul, Nat.mul_comm, pow_mul,ec,hr]; ring
  refine ⟨a,b,?_⟩
  intro x hx
  have eq : (x-r)*(x-r*e)*(x-r*e^2)=0 := by
    linear_combination hx-hr - x^2*r*he+x*r^2*(e*he) - r^3*ec
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using eq

end BSDFermatMovingFactors

import Mathlib

namespace CyclicLinkBound

/-- Sources and destinations: false = largest group, true = alternative group. -/
def action (i : Fin 5) (s : Bool) : Option Bool :=
  match i.val, s with
  | 1, false | 3, true => some true
  | 2, false | 4, true => none
  | _, _ => some false

abbrev Pattern := Fin 5 × Fin 5 × Fin 5
def noTriangle (p : Pattern) : Bool :=
  [false,true].all fun s => ((action p.1 s).bind (action p.2.1) |>.bind (action p.2.2)) != some s
def rank : Option Bool → ℕ
  | none => 0
  | some true => 1
  | some false => 2
def dominates (p q : Pattern) : Bool :=
  [false,true].all fun s =>
    decide (rank (action q.1 s) ≤ rank (action p.1 s) ∧
      rank (action q.2.1 s) ≤ rank (action p.2.1 s) ∧
      rank (action q.2.2 s) ≤ rank (action p.2.2 s))
def rotate (p : Pattern) : Pattern := (p.2.1,p.2.2,p.1)
def patterns : List Pattern := [(2,0,0),(4,0,1),(3,3,1),(1,1,1)]
theorem four_cases : ∀ a b c : Fin 5, noTriangle (a,b,c) = true →
    (patterns.any fun p => dominates p (a,b,c) || dominates (rotate p) (a,b,c) ||
      dominates (rotate (rotate p)) (a,b,c)) = true := by decide +kernel

/-- Twice the gap between the claimed link bound and the edge count of a pattern.
    The argument loss counts missing cross-edges relative to always choosing the largest target. -/
def gap (k a b c u v w loss : ℤ) : ℤ :=
  2*k^2+2*k+a*(a-1)+b*(b-1)+c*(c-1)+u*(u-1)+v*(v-1)+w*(w-1)-
    2*(k*(a+b+c)-loss)
private theorem consecutive (t : ℤ) : 0 ≤ t*(t+1) := by
  by_cases h : 0≤t
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
private theorem falling (t : ℤ) : 0 ≤ t*(t-1) := by
  simpa [mul_comm] using consecutive (t-1)

theorem case_one (k a b c u v w : ℤ) : 0 ≤ gap k a b c u v w (a*b) := by
  unfold gap
  nlinarith [consecutive (k-a-b),consecutive (k-c),falling u,falling v,falling w]

theorem case_two (k a b c u v w : ℤ) (hu : 0≤u) (hc : c≤k) :
    0 ≤ gap k a b c u v w (u*b+c*(a-u)) := by
  unfold gap
  nlinarith [consecutive (k-a-c),consecutive (k-b-u),falling v,falling w,mul_nonneg hu (sub_nonneg.mpr hc)]

theorem case_three (k a b c u v w : ℤ) (hu : 0≤u) (hv : 0≤v)
    (hw : w≤c) (hc : c≤k) (huw : u+w≤k) (hvw : v+w≤k) :
    0 ≤ gap k a b c u v w (u*(b-v)+v*(c-w)+c*(a-u)) := by
  have h : 0 ≤ u*(k-c)+v*(c-w)-u*v := by
    by_cases cmp : u≤v
    · nlinarith [mul_nonneg (sub_nonneg.mpr cmp) (sub_nonneg.mpr hw),
        mul_nonneg hu (show 0≤k-w-v by omega)]
    · nlinarith [mul_nonneg (show 0≤u-v by omega) (sub_nonneg.mpr hc),
        mul_nonneg hv (show 0≤k-w-u by omega)]
  unfold gap
  nlinarith [consecutive (k-a-c),consecutive (k-b-u),falling v,falling w]

theorem case_four (k a b c u v w : ℤ) (hk : 2≤k)
    (h1 : u≤a) (h2 : v≤b) (h3 : w≤c)
    (h4 : a+u≤k) (h5 : b+v≤k) (h6 : c+w≤k) :
    0 ≤ gap k a b c u v w (a*(b-v)+b*(c-w)+c*(a-u)) := by
  unfold gap
  nlinarith [mul_nonneg (show 0≤k by omega) (show 0≤k-2 by omega),
    sq_nonneg ((k-a-u)-(b-v)),sq_nonneg ((k-b-v)-(c-w)),sq_nonneg ((k-c-w)-(a-u)),
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
    mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3),
    mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h1)]
#print axioms four_cases
#print axioms case_one
#print axioms case_two
#print axioms case_three
#print axioms case_four
end CyclicLinkBound

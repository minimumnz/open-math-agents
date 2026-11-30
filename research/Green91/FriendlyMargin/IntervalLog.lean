import DyadicBoxes
import LogBounds

namespace FriendlyGaussian.Box

/-- Accumulate twice the odd powers divided by their degrees, retaining the
next odd power so the interval computation uses one multiplication per term. -/
def logSeries (x xSq : Box) : Nat → Box × Box
  | 0 => (point 0, x)
  | n+1 =>
    let (sum, term) := logSeries x xSq n
    let coefficient := point (2/(2*(n:ℚ)+1))
    ((sum.add ((term.mul coefficient).rounded)).rounded, (term.mul xSq).rounded)

theorem logSeries_sound {x xSq : Box} {u : ℝ} (h : x.Holds u)
    (hsq : xSq.Holds (u^2)) (n : Nat) :
    (logSeries x xSq n).1.Holds (logPoly n u) ∧
    (logSeries x xSq n).2.Holds (u^(2*n+1)) := by
  induction n with
  | zero => simpa [logSeries,logPoly] using And.intro (holds_point 0) h
  | succ n ih =>
    obtain ⟨sum, term⟩ := ih
    constructor
    · have c := holds_point (2/(2*(n:ℚ)+1))
      have e := (sum.add (term.mul c).rounded).rounded
      push_cast at e
      convert e using 1 <;> first | rfl | (rw [logPoly]; ring)
    · have e := (term.mul hsq).rounded
      convert e using 1 <;> first | rfl | (rw [← pow_add]; congr 1)

def normalizedLog (x : Box) : Box :=
  let u := ((x.sub (point 1)).div (x.add (point 1))).rounded
  let poly := (logSeries u ((u.mul u).rounded) 40).1
  poly.add ⟨-(1/10^38),1/10^38⟩

theorem normalizedLog_sound {x : Box} {v : ℝ} (h : x.Holds v)
    (lo : 0 ≤ x.lo) (h1 : 1≤v) (h2 : v≤2) : x.normalizedLog.Holds (Real.log v) := by
  have hden : 0 < (x.add (point 1)).lo := by change 0<x.lo+1; linarith
  have one : (point 1).Holds (1:ℝ) := by simpa using holds_point 1
  have hu := ((h.sub one).div (h.add one) hden).rounded
  have hsq := (hu.mul hu).rounded
  rw [← sq ((v-1)/(v+1))] at hsq
  have hp := (logSeries_sound hu hsq 40).1
  have err := abs_le.mp (unit_log_bound h1 h2)
  let radius : Box := ⟨-(1/10^38),1/10^38⟩
  have hr : radius.Holds (Real.log v-logPoly 40 ((v-1)/(v+1))) := by
    unfold Holds radius; norm_num at err ⊢; exact err
  exact (show logPoly 40 ((v-1)/(v+1)) + (Real.log v-logPoly 40 ((v-1)/(v+1))) = Real.log v by ring) ▸ hp.add hr

#print axioms normalizedLog_sound
end FriendlyGaussian.Box

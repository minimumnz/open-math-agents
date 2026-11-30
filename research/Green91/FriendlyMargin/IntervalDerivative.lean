import IntervalGaussian
import Curvature

namespace FriendlyGaussian.Box
open Real

def expSeriesBox (step : Box) : Nat → Box × Box
  | 0 => (point 0,point 1)
  | n+1 =>
    let (s,p) := expSeriesBox step n
    ((s.add (p.mul (point (1/(n.factorial:ℚ))))).rounded,(p.mul step).rounded)

theorem expSeriesBox_sound {s : Box} {u : ℝ} (h : s.Holds (-u)) (n : Nat) :
    (expSeriesBox s n).1.Holds (expPoly n u) ∧ (expSeriesBox s n).2.Holds ((-u)^n) := by
  induction n with
  | zero => simpa [expSeriesBox,expPoly] using And.intro (holds_point 0) (holds_point 1)
  | succ n ih =>
    constructor
    · have e := (ih.1.add (ih.2.mul (holds_point (1/(n.factorial:ℚ))))).rounded
      push_cast at e
      convert e using 1 <;> first | rfl | (rw [expPoly]; ring)
    · simpa only [expSeriesBox,pow_succ] using (ih.2.mul h).rounded

def expNegBox (u : Box) : Box :=
  let e : ℚ := 1/(20:Nat).factorial
  ((expSeriesBox ((point 0).sub u) 20).1.add ⟨-e,e⟩).rounded

theorem expNegBox_sound {u : Box} {v : ℝ} (h : u.Holds v) (h0 : 0≤v) (h1 : v≤1) :
    u.expNegBox.Holds (exp (-v)) := by
  unfold expNegBox
  have s := (holds_point 0).sub h
  have p := (expSeriesBox_sound (by simpa only [Rat.cast_zero,zero_sub] using s) 20).1
  have le := div_le_div_of_nonneg_right (pow_le_one₀ h0 h1 (n := 20)) (Nat.cast_nonneg (20:Nat).factorial : (0:ℝ)≤_)
  have err := abs_le.mp ((expPoly_error 20 h0).trans le)
  let rad : ℚ := 1/(20:Nat).factorial
  have hr : (⟨-rad,rad⟩ : Box).Holds (exp (-v)-expPoly 20 v) := by
    unfold Holds rad; push_cast; exact err
  simpa only [add_sub_cancel] using (p.add hr).rounded

def derivativeBox (a z : Box) : Box :=
  let negAZ := (point 0).sub (a.mul z)
  ((((point (-2)).mul ((z.mul z).expNegBox)).mul negAZ.scalarTail).div precisePi.rootBox).rounded

theorem derivativeBox_sound {a z : Box} {b t : ℝ} (ha : a.Holds (aspect b)) (hz : z.Holds t)
    (ht : t^2 ≤ 1) (hsize : |aspect b*t| ≤ 3) :
    (derivativeBox a z).Holds (fz b t) := by
  unfold derivativeBox fz
  have s := (holds_point 0).sub (ha.mul hz)
  simp only [Rat.cast_zero,zero_sub] at s
  have q := scalarTail_sound s (by simpa using hsize)
  rw [neg_neg] at q
  have hsq := hz.mul hz
  rw [←sq] at hsq
  have e := expNegBox_sound hsq (sq_nonneg _) ht
  have result := ((((holds_point (-2)).mul e).mul q).div
    (precisePi_sound.rootBox (by decide +kernel)) (by decide +kernel)).rounded
  simpa only [Rat.cast_neg,Rat.cast_ofNat] using result

#print axioms derivativeBox_sound
end FriendlyGaussian.Box

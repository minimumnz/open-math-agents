import DyadicBoxes
import GaussianSeries

namespace FriendlyGaussian.Box
open Real

def gaussianSeriesBox (x step : Box) : Nat → Box × Box
  | 0 => (point 0, x)
  | n+1 =>
    let (sum, power) := gaussianSeriesBox x step n
    let coeff := point (1 / ((2*(n:ℚ)+1)*n.factorial))
    ((sum.add (power.mul coeff)).rounded, (power.mul step).rounded)

theorem gaussianSeriesBox_sound {x step : Box} {v : ℝ} (h : x.Holds v)
    (hs : step.Holds (-v^2)) (n : Nat) :
    (gaussianSeriesBox x step n).1.Holds (gaussianPoly n v) ∧
    (gaussianSeriesBox x step n).2.Holds ((-1:ℝ)^n*v^(2*n+1)) := by
  induction n with
  | zero => simpa [gaussianSeriesBox, gaussianPoly] using And.intro (holds_point 0) h
  | succ n ih =>
    obtain ⟨s,p⟩ := ih
    constructor
    · have c := holds_point (1/((2*(n:ℚ)+1)*n.factorial))
      have e := (s.add (p.mul c)).rounded
      push_cast at e
      convert e using 1 <;> first | rfl | (rw [gaussianPoly]; ring)
    · have e := (p.mul hs).rounded
      convert e using 1 <;> first | rfl | (rw [pow_succ (-1:ℝ),show 2*(n+1)+1=(2*n+1)+2 by omega,pow_add]; ring)

def precisePi : Box := ⟨3.14159265358979323846,3.14159265358979323847⟩
theorem precisePi_sound : precisePi.Holds π := by
  norm_num [precisePi,Holds]; constructor <;> linarith [pi_gt_d20,pi_lt_d20]

def normTail (x : Box) : Box :=
  (gaussianSeriesBox x ((point 0).sub (x.mul x)).rounded 60).1

theorem normTail_sound {x : Box} {v : ℝ} (h : x.Holds v) :
    x.normTail.Holds (gaussianPoly 60 v) := by
  unfold normTail
  have s := ((holds_point 0).sub (h.mul h)).rounded
  simpa only [Rat.cast_zero,zero_sub,←sq] using
    (gaussianSeriesBox_sound h (by simpa only [Rat.cast_zero,zero_sub,←sq] using s) 60).1

def scalarTail (x : Box) : Box :=
  (point (1/2)).add (((normTail x).add ⟨-(1/10^22),1/10^22⟩).div precisePi.rootBox)

theorem scalarTail_sound {x : Box} {v : ℝ} (h : x.Holds v) (hv : |v| ≤ 3) :
    x.scalarTail.Holds (Q (-v)) := by
  unfold scalarTail
  have err := abs_le.mp (gaussianPoly_uniform v hv)
  let radius : Box := ⟨-(1/10^22),1/10^22⟩
  have hr : radius.Holds ((Q (-v)-1/2)*√π-gaussianPoly 60 v) := by
    unfold radius Holds; norm_num at err ⊢; exact err
  have r := (normTail_sound h).add hr
  rw [add_sub_cancel] at r
  have e := (holds_point (1/2)).add (r.div (precisePi_sound.rootBox (by decide +kernel)) (by decide +kernel))
  have pos := (sqrt_pos.mpr pi_pos).ne'
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,mul_div_cancel_right₀ _ pos,add_sub_cancel] using e

#print axioms scalarTail_sound
end FriendlyGaussian.Box

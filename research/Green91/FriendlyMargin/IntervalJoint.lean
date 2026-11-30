import IntervalAngle
import MeshDerivative

namespace FriendlyGaussian.Box
open Real

def jointBox (a z : Box) : Box :=
  let step := (point 0).sub (z.mul z)
  let base := (point 1).add (a.mul a)
  let scalar := (point (1/2)).add ((normTail ((point 0).sub z)).div precisePi.rootBox)
  let phase := a.angleBox.add (angularState a step.rounded base.rounded 59).total
  ((scalar.sub (phase.div precisePi)).add ⟨-(2/10^22),2/10^22⟩).rounded

theorem jointBox_sound {a z : Box} {b t : ℝ} (ha : a.Holds (aspect b)) (hz : z.Holds t)
    (valid : angleValid a) (hb : 0<b) (h1 : b≤1) (hsize : (1-b)/b≤225) (ht : t^2/b≤9) :
    (jointBox a z).Holds (overlap b t) := by
  unfold jointBox
  have neg := (holds_point 0).sub hz
  simp only [Rat.cast_zero,zero_sub] at neg
  have s := (holds_point (1/2)).add ((normTail_sound neg).div
    (precisePi_sound.rootBox (by decide +kernel)) (by decide +kernel))
  have step := ((holds_point 0).sub (hz.mul hz)).rounded
  have base := ((holds_point 1).add (ha.mul ha)).rounded
  simp only [Rat.cast_zero,zero_sub,←sq] at step
  simp only [Rat.cast_one,←sq] at base
  have ph := (angleBox_sound ha valid).add (angularState_sound ha step base 59).1
  have p := s.sub (ph.div precisePi_sound (by decide +kernel))
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at p
  change Holds _ (jointApprox b t) at p
  have err := abs_le.mp (jointApprox_error hb h1 hsize ht)
  have hr : (⟨-(2/10^22),2/10^22⟩ : Box).Holds (overlap b t-jointApprox b t) := by
    unfold Holds; norm_num at err ⊢; exact err
  simpa only [add_sub_cancel] using (p.add hr).rounded

def witnessJoint (b z : ℚ) := jointBox (aspectBox b) (point z)

theorem witnessJoint_sound {b z : ℚ} (hb : 0<b) (h1 : b≤1) (size : (1-b)/b≤225)
    (hz : z^2/b≤9) (hangle : angleValid (aspectBox b)) :
    (witnessJoint b z).Holds (overlap b z) := by
  apply jointBox_sound (aspectBox_sound (div_nonneg (sub_nonneg.mpr h1) hb.le)) (holds_point z)
    hangle (by exact_mod_cast hb) (by exact_mod_cast h1) (by exact_mod_cast size) (by exact_mod_cast hz)

#print axioms witnessJoint_sound
end FriendlyGaussian.Box

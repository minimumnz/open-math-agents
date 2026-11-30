import MeshEntropy
import IntervalJoint
import Assumption

namespace FriendlyGaussian.Box
open Real

def tangentBox (w v : ℚ) (p d : Box) : Box :=
  let slope := ((point (2*w)).mul (d.div p)).sub (point (4*v))
  (((point (-2*v^2)).add ((point (2*w)).mul p.logRange)).add
    ((slope.mul slope).mul (point (1/8)))).rounded

def goodLog (p : Box) : Prop :=
  0<p.lo ∧ 1 ≤ mantissa p.lo ∧ mantissa p.lo ≤ 2 ∧ 1 ≤ mantissa p.hi ∧ mantissa p.hi ≤ 2
instance (p : Box) : Decidable (goodLog p) := by unfold goodLog; infer_instance

theorem tangentBox_sound {γ b : ℝ} {w v : ℚ} {p d : Box}
    (hp : p.Holds (overlap b (γ+v))) (hd : d.Holds (fz b (γ+v))) (valid : goodLog p) :
    (tangentBox w v p d).Holds (tangentBound γ b w v) := by
  obtain ⟨pos,l1,l2,h1,h2⟩ := valid
  have slope := ((holds_point (2*w)).mul (hd.div hp pos)).sub (holds_point (4*v))
  have val := (holds_point (-2*v^2)).add ((holds_point (2*w)).mul (logRange_sound hp pos l1 l2 h1 h2))
  have e := (val.add ((slope.mul slope).mul (holds_point (1/8)))).rounded
  unfold tangentBox tangentBound scoreTerm logSlope
  push_cast at e
  unfold fz at e
  convert e using 1 <;> first | rfl | ring

def leafBox (u : ℚ) (left right : Box) : Box :=
  ((((point 2).mul logTwoBox).add ((point 2).mul (entropyBox u))).add left).add right

theorem leafBox_sound {l u v w : ℚ} {left right : Box}
    (hl : left.Holds (tangentBound gammaLo u l v))
    (hr : right.Holds (tangentBound gammaLo (1-(l:ℝ)) (1-(u:ℝ)) w))
    (h1 : 1 ≤ mantissa u) (h2 : mantissa u ≤ 2)
    (h3 : 1 ≤ mantissa (1-u)) (h4 : mantissa (1-u) ≤ 2) :
    (leafBox u left right).Holds (2*log 2+2*binEntropy u+
      tangentBound gammaLo u l v+tangentBound gammaLo (1-(l:ℝ)) (1-(u:ℝ)) w) := by
  have h := entropyBox_sound h1 h2 h3 h4
  have he : binEntropy (u:ℝ) = -(u:ℝ)*log u-(1-(u:ℝ))*log (1-(u:ℝ)) := by simp [binEntropy];ring
  rw [←he] at h
  unfold leafBox logTwoBox
  simpa only [Rat.cast_ofNat] using ((((holds_point 2).mul log_two_enclosure).add ((holds_point 2).mul h)).add hl).add hr

#print axioms leafBox_sound
end FriendlyGaussian.Box

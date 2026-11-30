import IntervalGaussian
import JointApprox

namespace FriendlyGaussian.Box

structure AngularState where
  total : Box
  power : Box
  basePower : Box
  momentBox : Box

/-- State after n terms. The next summand uses the stored moment and the next
power of the negative squared threshold. -/
def angularState (a step base : Box) : Nat → AngularState
  | 0 => ⟨point 0,step,point 1,a⟩
  | n+1 =>
    let t := angularState a step base n
    let k := (n:ℚ)+1
    let power := (t.basePower.mul base).rounded
    let moment := (((a.mul power).add ((point (2*k)).mul t.momentBox)).mul (point (1/(2*k+1)))).rounded
    let term := ((t.power.mul t.momentBox).mul (point (1/((n+1).factorial:ℚ)))).rounded
    ⟨(t.total.add term).rounded,(t.power.mul step).rounded,power,moment⟩

theorem angularState_sound {a step base : Box} {u z : ℝ} (ha : a.Holds u)
    (hs : step.Holds (-z^2)) (hb : base.Holds (1+u^2)) (n : Nat) :
    let t := angularState a step base n
    t.total.Holds (angularTerms n z u) ∧ t.power.Holds ((-z^2)^(n+1)) ∧
    t.basePower.Holds ((1+u^2)^n) ∧ t.momentBox.Holds (moment n u) := by
  induction n with
  | zero => simpa [angularState,angularTerms,moment] using
      And.intro (holds_point 0) ⟨hs,(by simpa using holds_point 1 : (point 1).Holds (1:ℝ)),ha⟩
  | succ n ih =>
    obtain ⟨total,power,basePower,m⟩ := ih
    have b := (basePower.mul hb).rounded
    rw [←pow_succ] at b
    have term := ((power.mul m).mul (holds_point (1/((n+1).factorial:ℚ)))).rounded
    have s := (total.add term).rounded
    have next := (((ha.mul b).add ((holds_point (2*((n:ℚ)+1))).mul m)).mul
      (holds_point (1/(2*((n:ℚ)+1)+1)))).rounded
    push_cast at next s
    refine ⟨?_,?_,b,?_⟩
    · convert s using 1 <;> first | rfl | (rw [angularTerms];ring)
    · simpa only [angularState,pow_succ _ (n+1)] using (power.mul hs).rounded
    · convert next using 1 <;> first | rfl | (rw [moment];ring)

#print axioms angularState_sound
end FriendlyGaussian.Box

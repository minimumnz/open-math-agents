import IntervalAngular

namespace FriendlyGaussian.Box
open Real

def atanState (x step : Box) : Nat → Box × Box
  | 0 => (point 0,x)
  | n+1 =>
    let (s,p) := atanState x step n
    ((s.add (p.mul (point (1/(2*(n:ℚ)+1))))).rounded,(p.mul step).rounded)

theorem atanState_sound {x step : Box} {t : ℝ} (h : x.Holds t) (hs : step.Holds (-t^2)) (n : Nat) :
    (atanState x step n).1.Holds (atanPoly n t) ∧
    (atanState x step n).2.Holds ((-1:ℝ)^n*t^(2*n+1)) := by
  induction n with
  | zero => simpa [atanState,atanPoly] using And.intro (holds_point 0) h
  | succ n ih =>
    constructor
    · have e := (ih.1.add (ih.2.mul (holds_point (1/(2*(n:ℚ)+1))))).rounded
      push_cast at e
      convert e using 1 <;> first | rfl | (rw [atanPoly];ring)
    · have e := (ih.2.mul hs).rounded
      convert e using 1 <;> first | rfl | (rw [pow_succ (-1:ℝ),show 2*(n+1)+1=(2*n+1)+2 by omega,pow_add];ring)

def atanBox (x : Box) := (atanState x ((point 0).sub (x.mul x)).rounded 40).1

theorem atanBox_sound {x : Box} {u : ℝ} (h : x.Holds u) : x.atanBox.Holds (atanPoly 40 u) := by
  apply (atanState_sound h _ 40).1
  simpa only [Rat.cast_zero,zero_sub,←sq] using ((holds_point 0).sub (h.mul h)).rounded

def unitAngle (x : Box) : Box :=
  if x.hi ≤ 1/2 then atanBox x else
    (precisePi.mul (point (1/4))).sub (atanBox (((point 1).sub x).div ((point 1).add x)).rounded)

def unitValid (x : Box) : Prop := x.hi ≤ 1/2 ∨ (1/2 < x.lo ∧ 0 < ((point 1).add x).lo)
instance (x : Box) : Decidable (unitValid x) := by unfold unitValid; infer_instance

theorem unitAngle_sound {x : Box} {u : ℝ} (h : x.Holds u) (valid : unitValid x) :
    x.unitAngle.Holds (if u≤1/2 then atanPoly 40 u else π/4-atanPoly 40 ((1-u)/(1+u))) := by
  unfold unitAngle
  split_ifs with hq hu hu
  · exact atanBox_sound h
  · exact False.elim (hu (h.2.trans (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hq)))
  · have lo := (valid.resolve_left hq).1
    exact False.elim ((not_lt_of_ge hu) ((by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr lo : (1:ℝ)/2 < x.lo).trans_le h.1))
  · have one : (point 1).Holds (1:ℝ) := by simpa using holds_point 1
    have v := ((one.sub h).div (one.add h) (valid.resolve_left hq).2).rounded
    have e := (precisePi_sound.mul (holds_point (1/4))).sub (atanBox_sound v)
    convert e using 1 <;> first | rfl | (push_cast;ring)

def inverseBox (x : Box) := ((point 1).div x).rounded

def angleBox (x : Box) :=
  if x.hi ≤ 1 then x.unitAngle else
    (precisePi.mul (point (1/2))).sub x.inverseBox.unitAngle

def angleValid (x : Box) : Prop :=
  if x.hi ≤ 1 then x.unitValid else 1 < x.lo ∧ x.inverseBox.unitValid
instance (x : Box) : Decidable (angleValid x) := by unfold angleValid; split <;> infer_instance

theorem angleBox_sound {x : Box} {u : ℝ} (h : x.Holds u) (valid : angleValid x) :
    x.angleBox.Holds (approxAngle u) := by
  change x.angleBox.Holds (if u≤1 then (if u≤1/2 then _ else _) else π/2-(if u⁻¹≤1/2 then _ else _))
  unfold angleValid at valid
  unfold angleBox
  by_cases k : x.hi ≤ 1
  · rw [if_pos k,if_pos (h.2.trans (by exact_mod_cast k))]
    exact unitAngle_sound h (by simpa [k] using valid)
  · rw [if_neg k] at valid ⊢
    have lo : (1:ℝ)<x.lo := by exact_mod_cast valid.1
    rw [if_neg (not_le.mpr (lo.trans_le h.1))]
    have one : (point 1).Holds (1:ℝ) := by simpa using holds_point 1
    have inv : x.inverseBox.Holds u⁻¹ := by
      simpa only [inverseBox,one_div] using (one.div h (zero_lt_one.trans valid.1)).rounded
    have e := (precisePi_sound.mul (holds_point (1/2))).sub (unitAngle_sound inv valid.2)
    convert e using 1 <;> first | rfl | (push_cast;ring)

#print axioms angleBox_sound
end FriendlyGaussian.Box

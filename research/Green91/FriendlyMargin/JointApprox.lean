import AngularSeries
import AngleBounds

namespace FriendlyGaussian
open Real Set

noncomputable def angularTerms : Nat → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, z, a => angularTerms n z a + (-z^2)^(n+1)/((n+1).factorial:ℝ)*moment n a

private theorem terms_eq (n : Nat) (z a : ℝ) :
    angularPoly n z a = arctan a+angularTerms n z a := by
  induction n with
  | zero => simp [angularTerms,angularPoly]
  | succ n ih =>
    change angularPoly n z a+_ = arctan a+(angularTerms n z a+_)
    rw [ih]; ring

/-- Finite arithmetic approximation for the joint probability. It uses the
overlap aspect, pi and its square root, and elementary argument reductions. -/
noncomputable def jointApprox (b z : ℝ) :=
  1/2 + gaussianPoly 60 (-z)/√π -
    (approxAngle (aspect b)+angularTerms 59 z (aspect b))/π

theorem jointApprox_error {b z : ℝ} (hb : 0<b) (h1 : b≤1) (hsize : (1-b)/b≤225)
    (hz : z^2/b≤9) : |overlap b z-jointApprox b z| ≤ 2/10^22 := by
  let a := aspect b
  have z3 : |z|≤3 := by
    have sq := (div_le_iff₀ hb).mp hz
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have q := gaussianPoly_uniform (-z) (by simpa using z3)
  rw [neg_neg] at q
  have H := angularPoly_uniform hb h1 hsize hz
  rw [terms_eq] at H
  have phase := approxAngle_error (a := a) (sqrt_nonneg _)
  have magQ :
      |((Q z-1/2)*√π-gaussianPoly 60 (-z))/√π| ≤ 1/10^22 := by
    rw [abs_div,abs_of_pos (sqrt_pos.mpr pi_pos)]
    exact (div_le_self (abs_nonneg _) ((le_sqrt (by norm_num) pi_pos.le).mpr (by linarith [pi_gt_d2]))).trans q
  have magA :
      |((Q z-overlap b z)*π-(arctan a+angularTerms 59 z a))/π| ≤ 1/10^23 := by
    rw [abs_div,abs_of_pos pi_pos]
    exact (div_le_self (abs_nonneg _) (by linarith [pi_gt_d2])).trans H
  have magP : |(arctan a-approxAngle a)/π| ≤ 1/10^24 := by
    rw [abs_div,abs_of_pos pi_pos]
    exact (div_le_self (abs_nonneg _) (by linarith [pi_gt_d2])).trans phase
  let qerr := ((Q z-1/2)*√π-gaussianPoly 60 (-z))/√π
  let aerr := ((Q z-overlap b z)*π-(arctan a+angularTerms 59 z a))/π
  let perr := (arctan a-approxAngle a)/π
  have diff : overlap b z-jointApprox b z = qerr-aerr-perr := by
    unfold jointApprox qerr aerr perr a
    field_simp [pi_pos.ne',(sqrt_pos.mpr pi_pos).ne']; ring
  rw [diff]
  calc _ ≤ |qerr-aerr|+|perr| := abs_sub _ _
       _ ≤ |qerr|+|aerr|+|perr| := by linarith [abs_sub qerr aerr]
       _ ≤ _ := by
         change |qerr|≤_ at magQ
         change |aerr|≤_ at magA
         change |perr|≤_ at magP
         linarith

#print axioms jointApprox_error
end FriendlyGaussian

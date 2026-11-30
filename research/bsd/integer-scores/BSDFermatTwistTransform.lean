import BSDFermatCubicTheta
import BSDFermatTwistCoefficients

/-! Finite Fourier transform of the Fermat cubic's lattice weight twisted by a Jacobi symbol. -/
namespace BSDFermatTwistTransform
open BSDMordellPrior OMAF36 BSDFermatTwistCoefficients BSDFermatCubicTheta
noncomputable section

def sign (d : ℕ) : ℤ := if d%3=1 then 1 else -1

theorem sign_cases (d : ℕ) : sign d = 1 ∨ sign d = -1 := by unfold sign; split <;> simp

def twistWeight (d : ℕ) (x y : ℤ) := weight x y * jacobiSym (x^2+3*y^2) d

private theorem shift (a b q : ℤ) :
    weight (a+6*q) b=weight a b ∧ weight a (b+6*q)=weight a b := by
  simp [weight]

theorem periodic (d : ℕ) : BSDMordellPrior.OMATW.IsPeriodic2 (6*d) (twistWeight d) := by
  intro a b
  have hM : ((6*d:ℕ):ℤ)=6*(d:ℤ) := by push_cast; ring
  rw [hM]
  unfold twistWeight
  constructor
  · rw [(shift a b d).1]
    congr 1
    apply jacobiSym.mod_left'
    rw [show (a+6*(d:ℤ))^2+3*b^2=(a^2+3*b^2)+d*(12*a+36*d) by ring,Int.add_mul_emod_self_left]
  · rw [(shift a b d).2]
    congr 1
    apply jacobiSym.mod_left'
    rw [show a^2+3*(b+6*(d:ℤ))^2=(a^2+3*b^2)+d*(36*b+108*d) by ring,Int.add_mul_emod_self_left]

private theorem transform6 (c : ℤ) (hc : c=1 ∨ c= -1) (k l : ℤ) :
    BSDMordellPrior.OMARN.leadN_T 6 (fun a b ↦ weight (c*a) (c*b)) k l =
      if (k-l)%2=0 then (c:ℝ)*Real.sqrt 3*(leadF_leg3 k:ℝ) else 0 := by
  rw [leadF_T6]
  simp only [leadF_sum_Ico6]
  have hk : k%6=0 ∨ k%6=1 ∨ k%6=2 ∨ k%6=3 ∨ k%6=4 ∨ k%6=5 := by omega
  have hl : l%2=0 ∨ l%2=1 := by omega
  rcases hc with rfl|rfl <;> norm_num [weight,leadF_c6,leadF_s6,leadF_leg3] <;>
    rcases hk with h|h|h|h|h|h <;> rcases hl with j|j <;>
    simp (disch := omega) only [if_pos,if_neg] <;> norm_num

theorem transform {d : ℕ} (hd : Squarefree d) (ha : Away d) (k l : ℤ) :
    BSDMordellPrior.OMARN.leadN_T (6*d) (twistWeight d) k l =
      if (k-l)%2=0 then (d:ℝ)*(jacobiSym (3*k^2+l^2) d:ℝ)*(sign d:ℝ)*Real.sqrt 3*(leadF_leg3 k:ℝ) else 0 := by
  obtain ⟨h2,h3⟩ := leadF2_mod ha
  have he : (d:ℤ) ≡ sign d [ZMOD 6] := by
    change (d:ℤ)%6 = sign d%6
    unfold sign
    split <;> omega
  have hh : (fun a b : ℤ ↦ weight ((d:ℤ)*a) ((d:ℤ)*b)) =
      fun a b ↦ weight (sign d*a) (sign d*b) := by
    funext a b
    simp only [weight,show ((d:ℤ)*a)%6=(sign d*a)%6 from he.mul_right a,
      show ((d:ℤ)*b)%6=(sign d*b)%6 from he.mul_right b]
  change BSDMordellPrior.OMARN.leadN_T (6*d) (fun a b ↦ weight a b * jacobiSym (a^2+3*b^2) d) k l = _
  rw [leadF2_T_twist hd ha weight shift,hh,transform6 _ (sign_cases _) k l]
  split_ifs <;> ring

theorem jacobi_four_mul {d : ℕ} (ha : Away d) (z : ℤ) :
    jacobiSym (4*z) d=jacobiSym z d := by rw [jacobiSym.mul_left,leadF_jacobi_four (leadF2_mod ha).1,one_mul]

end
end BSDFermatTwistTransform

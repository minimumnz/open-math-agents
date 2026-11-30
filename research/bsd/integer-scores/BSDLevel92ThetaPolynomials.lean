import BSDLevel92Inputs
import BSDTheta23Vacuum

/-! Integral polynomial expressions for the three differential inputs in terms
of the six binary theta expansions, in every coefficient. -/
namespace BSDLevel92ThetaPolynomials
open PowerSeries BSDTheta23Gluing BSDTheta23Vacuum BSDThetaProducts BSDOddThetaCoefficients
open BSDBinaryDissection BSDLevel92Theta BSDLevel92Inputs BSDLevel92Coordinate
open scoped PowerSeries
noncomputable section

def R (f : Family) (d : ℕ) : ℤ⟦X⟧ := mk (r (dilate d (lattice f)))

private theorem even_pair (n : ℕ) : 2∣r (twice U) n+r (twice V) n ∧ 2∣r (twice V) n-r (twice U) n := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    have eu := BSDBinaryRepParity.rep_even (twice U) (reduced_dilate (by decide : 0<2)
      (by norm_num [BSDBinaryTheta.Reduced,U])) (Nat.succ_pos n)
    have ev := BSDBinaryRepParity.rep_even (twice V) (reduced_dilate (by decide : 0<2)
      (by norm_num [BSDBinaryTheta.Reduced,V])) (Nat.succ_pos n)
    unfold r; exact_mod_cast And.intro (dvd_add eu ev) (show (2:ℤ)∣
      (BSDBinaryRepresentations.rep (twice V) (n+1):ℤ)-BSDBinaryRepresentations.rep (twice U) (n+1) from
      dvd_sub (by exact_mod_cast ev) (by exact_mod_cast eu))

theorem numerator_eq : N=R .principal 2+R .other 2 := by
  ext n; change coeff n (C (2:ℤ)*BSDLevel92Coordinate.numerator)=_
  simp only [coeff_C_mul,BSDLevel92Coordinate.numerator,coeff_mk,map_add,R,lattice]
  have h := (even_pair n).1
  change 2*((r (twice V) n+r (twice U) n)/2)=r (twice V) n+r (twice U) n
  omega

theorem denominator_eq : D=R .principal 2-R .other 2 := by
  ext n; rw [D,show 2*X^2*denominator=X^2*(C (2:ℤ)*denominator) by simp; ring,coeff_X_pow_mul']
  simp only [R,map_sub,coeff_mk,lattice]
  split_ifs with h
  · rw [coeff_C_mul,denominator,coeff_mk,show n-2+2=n by omega]
    have hd := (even_pair n).2
    change 2*((r (twice V) n-r (twice U) n)/2)=r (twice V) n-r (twice U) n
    omega
  · interval_cases n <;> decide +kernel

private theorem conv_series (a b : ℕ → ℤ) (n : ℕ) : coeff n (mk a*mk b)=conv a b n := by
  rw [coeff_mul]; simp [conv]

private theorem differential_series : F=mk (oddHalf U)*mk weightU+mk (oddHalf V)*mk weightV := by
  ext n
  have e (n : ℕ) : coeff n F=coefficient n := by
    cases n with
    | zero => rw [F,coeff_zero_X_mul]; decide +kernel
    | succ n => rw [F,coeff_succ_X_mul,differential,coeff_mk]
  rw [e,map_add,conv_series,conv_series]; rfl

theorem twice_differential : 2*F=
    (R .other 1-R .other 2-R .principal 2+R .other 4)*(2*R .other 2-3*R .principal 4)+
    (R .principal 1-2*R .other 2+R .principal 4)*(-R .other 2-R .principal 2+3*R .other 4) := by
  have A : 2*mk (oddHalf U)=R .other 1-R .other 2-R .principal 2+R .other 4 := by
    ext n; change coeff n (C (2:ℤ)*_)=_
    simp only [coeff_C_mul,R,coeff_mk,map_add,map_sub]; exact (dissection n).1
  have B : 2*mk (oddHalf V)=R .principal 1-2*R .other 2+R .principal 4 := by
    ext n; rw [show (2:ℤ⟦X⟧)=C (2:ℤ) by simp]
    simp only [coeff_C_mul,R,coeff_mk,map_add,map_sub]; exact (dissection n).2
  have C₁ : mk weightU=2*R .other 2-3*R .principal 4 := by
    ext n
    rw [show (2:ℤ⟦X⟧)=C (2:ℤ) by simp,show (3:ℤ⟦X⟧)=C (3:ℤ) by simp]
    simp only [coeff_C_mul,R,coeff_mk,map_sub]; rfl
  have C₂ : mk weightV= -R .other 2-R .principal 2+3*R .other 4 := by
    ext n
    rw [show (3:ℤ⟦X⟧)=C (3:ℤ) by simp]
    simp only [coeff_C_mul,R,coeff_mk,map_neg,map_sub,map_add]; rfl
  rw [←A,←B,←C₁,←C₂,differential_series]; ring

end
end BSDLevel92ThetaPolynomials

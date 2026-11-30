import BSDReflectedCusps

/-! An eighth translate of the conductor-32 primitive gives the conductor-64 primitive. -/
namespace BSDEighthTranslate
noncomputable section
open OMABL Complex BSDReflectedCusps

def phase : ℂ := leadB_e 1 (1/8)
def coeff (n m : ℕ) : ℝ := ((OMATW.twCoeff 4 n m:ℤ):ℝ)

theorem phase_ne_zero : phase≠0 := Complex.exp_ne_zero _

private theorem phase_class {m d : ℕ} (h : m%8=d) : leadB_e m (1/8)=leadB_e d (1/8) := by
  have he : m=8*(m/8)+d := by omega
  unfold leadB_e
  have H : 2*(Real.pi:ℂ)*I*(m:ℂ)*(1/8)=(m/8:ℕ)*(2*(Real.pi:ℂ)*I)+2*(Real.pi:ℂ)*I*d*(1/8) := by
    conv_lhs => rw [he]
    push_cast; ring
  rw [H,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,one_mul]

private theorem five : leadB_e 5 (1/8)= -phase := by
  unfold phase leadB_e
  rw [show 2*(Real.pi:ℂ)*I*(5:ℕ)*(1/8)=2*(Real.pi:ℂ)*I*(1:ℕ)*(1/8)+(Real.pi:ℂ)*I by norm_num; ring,
    Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]

theorem translate (n : ℕ) (z : ℂ) : leadB_F (leadB_tw n) (z+1/8)=phase*leadB_F (coeff n) z := by
  unfold leadB_F; rw [← tsum_mul_left]
  apply tsum_congr; intro m
  rw [leadB_e_add]
  unfold leadB_tw coeff OMATW.twCoeff
  rw [OMATW.tw4A2_baseCoeff_one,OMATW.tw4A2_baseCoeff_four,OMACM8.cmTw]
  by_cases hm : m%4=1
  · have h8 : m%8=1 ∨ m%8=5 := by omega
    rcases h8 with h|h
    · rw [phase_class h]; change _=leadB_e 1 (1/8)*_
      have hh : OMACM8.chi8Z m=1 := by simp [OMACM8.chi8Z,h]
      rw [hh]; push_cast; ring
    · rw [phase_class h,five]
      have hh : OMACM8.chi8Z m= -1 := by simp [OMACM8.chi8Z,h]
      rw [hh]; push_cast; ring
  · have H := OMARN.leadN_twCoeff_supp 4 (by decide) (n:ℤ) hm
    unfold OMATW.twCoeff at H; rw [OMATW.tw4A2_baseCoeff_four] at H
    have Hz : jacobiSym (n:ℤ) m*OMACM.cmCoeff m=0 := by exact_mod_cast H
    rw [show jacobiSym (n:ℤ) m*(OMACM8.chi8Z m*OMACM.cmCoeff m)=OMACM8.chi8Z m*(jacobiSym (n:ℤ) m*OMACM.cmCoeff m) by ring,Hz]; simp
end
end BSDEighthTranslate

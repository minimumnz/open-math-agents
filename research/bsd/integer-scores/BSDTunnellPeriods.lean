import BSDTunnellEuler
import BSDCentralMagnitude
import CW_T_R1_H2_R1_H1

/-! A single nonzero even twist identifies the period used in the finite
certificate up to a rational multiple of the real elliptic period. This
gives rationality of every positive-sign odd twist in the same period. -/
namespace BSDTunnellPeriods
noncomputable section
open OMABL BSDJacobiPeriods BSDCentralMagnitude BSDTunnellEuler MeasureTheory Set

def period (x : ℝ) : ℝ := ∫ t in Ioi x, (Real.sqrt (t^3-x^2*t))⁻¹

theorem base_rational : ∃ q : ℚ, leadB_omega0=(q:ℝ)*period 1 := by
  have hs : Squarefree 114 := by decide +kernel
  have hm : Squarefree 57 := by decide +kernel
  obtain ⟨hd,hL⟩ := BSDEvenTwistMellin.continuation (n:=57) hm (by decide) (by decide)
  have hex : ¬(114=2 ∨ ∃ p : ℕ, p.Prime ∧ p%8=5 ∧ 114=2*p) := by
    rintro (h|⟨p,hp,_,he⟩)
    · norm_num at h
    · have e : p=57 := by omega
      exact (by decide : ¬ Nat.Prime 57) (e ▸ hp)
  obtain ⟨r,hr⟩ := VerifiedCW.CW_T_R1_H2_R1_H1 114 hs (by decide) hex (BSDEvenTwistMellin.canonical 57)
    ⟨fun z _ ↦ hd.analyticAt z,fun s h ↦ by rw [hL.2 s (by change 3/2<s; linarith)]; exact hasProd hs s h⟩
  change _ = (r:ℂ)*(period 1:ℂ)/(Real.sqrt 114:ℂ) at hr
  have hn := congrArg (fun z : ℂ ↦ ‖z‖) hr
  have pp : 0<period 1 := TunnellCoates.realPeriod_one_pos
  change ‖BSDEvenTwistMellin.canonical 57 1‖ = ‖(r:ℂ)*(period 1:ℂ)/(Real.sqrt 114:ℂ)‖ at hn
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pp,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at hn
  have h := even_magnitude (n:=57) hm (by decide)
  have hc : integerCertificate 114=16 := by
    rw [← half_eq hs]; exact examples.2.2.2.2
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*57=114 by norm_num] at h
  change Real.sqrt 114 * ‖BSDEvenTwistMellin.canonical 57 1‖ = 2*leadB_omega0*|((integerCertificate 114:ℤ):ℝ)| at h
  rw [hc,hn] at h
  have hrn : ‖(r:ℂ)‖=|(r:ℝ)| := by
    rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
  rw [hrn] at h
  norm_num only [Int.cast_ofNat,abs_of_pos (by norm_num : (0:ℝ)<16)] at h
  field_simp [show Real.sqrt 114 ≠ 0 by positivity] at h
  refine ⟨|r|/32,?_⟩
  push_cast
  linarith

theorem odd_central_rational {n : ℕ} (hs : Squarefree n) (h8 : n%8=1 ∨ n%8=3) :
    ∃ q : ℚ, BSDPrimeAbel.canonical n 1=(q:ℂ)*(period n:ℂ) := by
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  have hn : 0<(n:ℝ) := by exact_mod_cast ho.pos
  obtain ⟨q,hq⟩ := base_rational
  have h := odd_magnitude hs h8
  have hc := BSDCuspTwist.central_eq_omega hs ho h8
  let a := leadB_omega (leadB_tw n) (BSDPrimeAbel.scale n)
  change BSDPrimeAbel.canonical n 1=(a:ℂ) at hc
  rw [hc,Complex.norm_real,Real.norm_eq_abs,hq] at h
  let b : ℚ := q*|(integerCertificate n:ℚ)|
  have hb : (b:ℝ)*period 1 = (q:ℝ)*period 1*|((integerCertificate n:ℤ):ℝ)| := by
    dsimp [b]; push_cast; ring
  have hp : period n=period 1/Real.sqrt n := TunnellCoates.realPeriod_eq hn
  have ha : |a|=(b:ℝ)*period n := by
    rw [hp,← mul_div_assoc]
    exact (eq_div_iff (Real.sqrt_pos.mpr hn).ne').mpr (by rw [hb,←h]; ring)
  by_cases hsign : 0≤a
  · rw [abs_of_nonneg hsign] at ha
    refine ⟨b,?_⟩
    rw [hc,ha]; push_cast; rfl
  · rw [abs_of_neg (lt_of_not_ge hsign)] at ha
    refine ⟨-b,?_⟩
    rw [hc,show a= -((b:ℝ)*period n) by linarith]
    push_cast; ring

end
end BSDTunnellPeriods

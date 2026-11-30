import BSDFermatTwistTheta
import BSDFermatCubicCentral
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Cusp values for the conductor-27 Fermat newform using translation by one third and Fricke inversion. -/
namespace BSDFermatThirdPeriods
open BSDMordellPrior.OMABL BSDMordellScaling Filter Complex
open scoped Topology
noncomputable section

def base (n : ℕ) : ℝ := (curve (16:ℚ)).LFunction n
abbrev κ := BSDFermatCubicCentral.scale
abbrev ω := leadB_omega base κ

theorem bound : ∀ n : ℕ, |base n|≤3*n := BSDMordellPrior.OMACM8.real_bound BSDFermatCubicDual.bound

theorem scale_eq : 27*κ^2=4*Real.pi^2 := by
  unfold κ BSDFermatCubicCentral.scale
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤27)
  field_simp; nlinarith

theorem inversion (t : ℝ) (ht : 0<t) :
    (∑' n : ℕ, base n*Real.exp (-κ*n/t))=t^2*∑' n : ℕ, base n*Real.exp (-κ*n*t) := by
  convert BSDFermatCubicTheta.inversion t ht using 1
  · apply tsum_congr; intro n; unfold κ BSDFermatCubicCentral.scale base; congr 2; ring
  · congr 1; apply tsum_congr; intro n; unfold κ BSDFermatCubicCentral.scale base; congr 2; ring

def ζ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)
theorem cube : ζ^3=1 := by
  unfold ζ; rw [←Complex.exp_nat_mul]; norm_num; convert Complex.exp_two_pi_mul_I using 2 <;> ring

private theorem multiplier {m : ℕ} (hm : m%3=1) : leadB_e m (1/3)=ζ := by
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, m=3*j+1 := ⟨m/3,by omega⟩
  unfold leadB_e ζ
  rw [show 2*(Real.pi:ℂ)*I*((3*j+1:ℕ):ℂ)*(1/3) = (j:ℂ)*(2*(Real.pi:ℂ)*I)+2*(Real.pi:ℂ)*I/3 by push_cast; ring,
    Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,one_mul]

private theorem advance_series (a : ℕ → ℂ) (ha : ∀ n : ℕ, n%3≠1 → a n=0) (z : ℂ) :
    (∑' n : ℕ, a n*leadB_e n (z+1/3))=ζ*∑' n : ℕ, a n*leadB_e n z := by
  rw [←tsum_mul_left]; apply tsum_congr; intro n; rw [leadB_e_add]
  by_cases h : n%3=1
  · rw [multiplier h]; ring
  · simp [ha n h]

private theorem shifts (z : ℂ) : leadB_F base (z+1/3)=ζ*leadB_F base z ∧
    leadB_f base (z+1/3)=ζ*leadB_f base z := by
  have h (n : ℕ) (hn : n%3≠1) : base n=0 := by simp [base,BSDFermatCubicCoefficients.coeff_zero hn]
  exact ⟨advance_series _ (fun n hn ↦ by simp [h n hn]) z,advance_series _ (fun n hn ↦ by simp [h n hn]) z⟩

private theorem translate {r x : ℝ} {z μ : ℂ} (h : leadB_Good base ω r z)
    (hshift : ∀ t : ℂ, leadB_F base (t+x)=μ*leadB_F base t ∧ leadB_f base (t+x)=μ*leadB_f base t) :
    leadB_Good base ω (r+x) (μ*z) := by
  have e (t : ℝ) : ((r+x:ℝ):ℂ)+(t:ℂ)*I=((r:ℂ)+(t:ℂ)*I)+x := by push_cast; ring
  constructor
  · rw [show (ω:ℂ)*(μ*z)=μ*((ω:ℂ)*z) by ring]; apply (h.1.const_mul μ).congr
    intro t; rw [e,(hshift _).1]
  · have hh := h.2.const_mul μ; rw [mul_zero] at hh; apply hh.congr
    intro t; rw [e,(hshift _).2]; ring

structure State where
  point : ℚ
  a : ℤ
  b : ℤ
  c : ℤ

def State.value (s : State) : ℂ := s.a+s.b*ζ+s.c*ζ^2
private def Good (s : State) := leadB_Good base ω (s.point:ℝ) s.value
inductive Move | plus | minus | inv

def move (m : Move) (s : State) : State := match m with
  | .plus => ⟨s.point+1/3,s.c,s.a,s.b⟩
  | .minus => ⟨s.point-1/3,s.b,s.c,s.a⟩
  | .inv => if s.point=0 then s else ⟨-1/(27*s.point),1-s.a,-s.b,-s.c⟩

private theorem good_move (m : Move) (s : State) (h : Good s) : Good (move m s) := by
  cases m with
  | plus =>
    have H := translate (x:=1/3) (μ:=ζ) h (by intro t; push_cast; exact shifts t)
    simp only [Good,move,State.value] at H ⊢; push_cast
    convert H using 1 <;> linear_combination -(s.c:ℂ)*cube
  | minus =>
    have H := translate (x:= -(1/3)) (μ:=ζ^2) h (by
      intro t; push_cast
      have hh := shifts (t+ -(1/3)); rw [neg_add_cancel_right] at hh
      constructor
      · rw [hh.1]; linear_combination -(leadB_F base (t+ -(1/3)))*cube
      · rw [hh.2]; linear_combination -(leadB_f base (t+ -(1/3)))*cube)
    simp only [Good,move,State.value] at H ⊢; push_cast
    convert H using 1 <;> first | (solve | ring) | linear_combination -((s.b:ℂ)+(s.c:ℂ)*ζ)*cube
  | inv =>
    by_cases hz : s.point=0
    · simpa only [move,if_pos hz] using h
    have hr : (s.point:ℝ)≠0 := by exact_mod_cast hz
    have hr' : -1/(27*(s.point:ℝ))≠0 := by positivity
    have H := leadB_good_inv bound BSDFermatCubicCentral.scale_pos scale_eq inversion hr' (β':=s.value)
    rw [show -1/(27*(-1/(27*(s.point:ℝ))))=s.point by field_simp] at H
    have HH := H h
    unfold Good move; rw [if_neg hz]; unfold State.value at HH ⊢; push_cast
    convert HH using 1 <;> ring

def run : List Move → State
  | [] => ⟨0,1,0,0⟩
  | m::ms => move m (run ms)

theorem run_good (ms : List Move) : leadB_Good base ω ((run ms).point:ℝ) (run ms).value := by
  induction ms with
  | nil => simpa [run,State.value] using leadB_good_zero bound BSDFermatCubicCentral.scale_pos scale_eq inversion
  | cons m ms ih => exact good_move m (run ms) ih

end
end BSDFermatThirdPeriods

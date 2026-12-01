import BSDFixedHorner
import BSDFermatCentralTest

/-! Prove exact vanishing by enclosing a damped Fourier sum inside the gap
between zero and the first possible nonzero lattice norm. -/
namespace BSDFermatCentralEnclosure
open BSDFermatCentralTest BSDFermatTwistTheta BSDFermatTwistParity BSDFermatThirdPeriods
open BSDFermatTwistCoefficients BSDFermatEisensteinSymbol BSDIteratedBirch BSDMordellPrior.OMABL

theorem period_lower : (1:ℝ)/16≤ω := by
  let k := BSDFermatCubicCentral.scale
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ)≤27)
  have rp : 0<Real.sqrt 27 := by positivity
  have kl : 1≤k := by
    apply (le_div_iff₀ rp).mpr
    nlinarith [Real.pi_gt_three]
  have ku : k≤2 := by
    apply (div_le_iff₀ rp).mpr
    nlinarith [Real.pi_lt_four]
  have x : Real.exp (-k)≤1/2 := by
    rw [Real.exp_neg,←one_div]; apply one_div_le_one_div_of_le (by norm_num)
    exact Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr kl)
  have x' : 1/8≤Real.exp (-k) := by
    rw [Real.exp_neg,←one_div]; apply one_div_le_one_div_of_le (Real.exp_pos _)
    apply (Real.exp_le_exp.mpr ku).trans
    rw [show (2:ℝ)=(2:ℕ)*1 by norm_num,Real.exp_nat_mul]
    nlinarith only [pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2]
  have z := BSDFermatCubicCentral.leading_bound BSDFermatCubicDual.bound
    (by rw [BSDFermatCubicCoefficients.coeff]; decide +kernel)
    (BSDFermatCubicCoefficients.coeff_zero (by decide)) (BSDFermatCubicCoefficients.coeff_zero (by decide)) x
  change _ ≤ 2*∑' n : ℕ, ((BSDMordellScaling.curve (16:ℚ)).LFunction n:ℝ)*Real.exp (-k*n)/n
  linarith

private noncomputable def shifted (a : ℕ → ℤ) (x : ℝ) :=
  ∑' j : ℕ, ((a (1+j):ℝ)/(1+j:ℕ))*x^j

private theorem shift_eq (a : ℕ → ℤ) (hb : ∀ n, |a n|≤3*(n:ℤ)) {k : ℝ} (hk : 0<k) :
    leadB_omega (fun n ↦ (a n:ℝ)) k=2*(Real.exp (-k)*shifted a (Real.exp (-k))) := by
  let x := Real.exp (-k)
  let f := fun n : ℕ ↦ (a n:ℝ)*Real.exp (-k*n)/n
  have eq (n : ℕ) : Real.exp (-k*n)=x^n := by rw [←Real.exp_nat_mul]; congr 1; ring
  have H : Summable f := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos (-k)).le
      (Real.exp_lt_one_iff.mpr (by linarith : -k<0))).mul_left 3)
    intro n
    rcases Nat.eq_zero_or_pos n with rfl|p
    · simp [f]
    have hn : (0:ℝ)<n := by exact_mod_cast p
    have h : |(a n:ℝ)|≤3*n := by exact_mod_cast hb n
    dsimp [f]; rw [eq,abs_div,abs_mul,abs_of_nonneg (pow_nonneg (Real.exp_pos (-k)).le _),abs_of_pos hn]
    apply (div_le_iff₀ hn).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg (Real.exp_pos (-k)).le n)]
  change 2*∑' n, f n=2*(x*shifted a x)
  rw [H.tsum_eq_zero_add,show f 0=0 by simp [f],zero_add]
  congr 1
  unfold shifted
  rw [←tsum_mul_left]; apply tsum_congr; intro j
  dsimp only [f]; rw [eq,pow_succ,Nat.add_comm 1 j]; push_cast; ring

/-- Two finite integer bounds, for opposite coefficient signs, can certify
that the integral central score is zero. -/
theorem score_zero {d P l u N E : ℕ} (sf : Squarefree d) (ha : Away d) (h3 : d%3=1)
    (hl : 0<l) (lu : l≤u) (up : u≤P)
    (xl : 1-(u:ℝ)/P ≤ Real.exp (-scale d)) (xu : Real.exp (-scale d) ≤ 1-(l:ℝ)/P)
    (plus : -(E:ℤ) ≤ BSDFixedHorner.run P l u (c d) 1 N)
    (minus : -(E:ℤ) ≤ BSDFixedHorner.run P l u (fun n ↦ -c d n) 1 N)
    (gap : (d:ℚ)*(2*(E:ℚ)/P)^2 < (1/16:ℚ)^2) : score d=0 := by
  let x := Real.exp (-scale d)
  let s := shifted (c d) x
  have p : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  have k := scale_pos sf
  have lo := (show -(E:ℝ)≤_ by exact_mod_cast plus).trans (BSDFixedHorner.lower hl lu up (c d) (BSDFermatTwistParity.bound d) 1 N (by decide) xl xu)
  change -(E:ℝ)≤P*s at lo
  have hi := (show -(E:ℝ)≤_ by exact_mod_cast minus).trans (BSDFixedHorner.lower hl lu up (fun n ↦ -c d n)
    (by simpa using BSDFermatTwistParity.bound d) 1 N (by decide) xl xu)
  have ident : shifted (fun n ↦ -c d n) x= -s := by
    unfold shifted; dsimp [s,shifted]; rw [←tsum_neg]; apply tsum_congr; intro j; push_cast; ring
  change -(E:ℝ)≤P*shifted (fun n ↦ -c d n) x at hi
  rw [ident] at hi
  have ab : |s|≤(E:ℝ)/P := abs_le.mpr ⟨by rw [neg_div',div_le_iff₀ p]; linarith, (le_div_iff₀ p).mpr (by linarith)⟩
  have mag := congrArg (fun z : ℂ ↦ ‖z‖^2) (even_identity sf ha h3).symm
  have odd := Nat.odd_iff.mpr (BSDMordellPrior.OMAF36.leadF2_mod ha).1
  have g := BSDCentralMagnitude.factor_norm _ (of_factors odd)
  rw [Nat.prod_primeFactorsList sf.ne_zero] at g
  simp only [norm_mul,mul_pow,g,norm_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos omega_pos] at mag
  rw [shift_eq (c d) (BSDFermatTwistParity.bound d) k] at mag
  change (d:ℝ)*|2*(x*s)|^2 = ω^2*normForm (symbol d 0) at mag
  have xx : x≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have maxval : |2*(x*s)|≤2*(E:ℝ)/P := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (Real.exp_pos _),mul_div_assoc]
    gcongr; exact (mul_le_of_le_one_left (abs_nonneg _) xx).trans ab
  have est := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) maxval 2) (Nat.cast_nonneg (α:=ℝ) d)
  have gap' := (Rat.cast_lt (K:=ℝ)).mpr gap
  push_cast at gap'
  by_contra ne
  have pos : (1:ℝ)≤normForm (symbol d 0) := by
    have H := nonneg d
    have h : 1 ≤ score d := by omega
    simpa [score,h3] using (show (1:ℝ)≤(score d:ℝ) by exact_mod_cast h)
  have w := mul_le_mul_of_nonneg_left pos (sq_nonneg ω)
  nlinarith only [est,gap',mag,w,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/16) period_lower 2]

end BSDFermatCentralEnclosure

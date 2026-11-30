import BSDFermatTwoMoments

/-! A uniform obstruction to the single-leading-coefficient second-moment
certificate. The fourth coefficient is negative for every odd Fermat twist. -/
namespace BSDFermatMomentObstruction
open BSDFermatTwistTheta BSDFermatTwoMoments BSDSecondCertificate
noncomputable section

theorem fourth {d : ℕ} (hd : Odd d) : c d 4 = -2 := by
  have base : c 1 4 = -2 := by
    rw [c,jacobiSym.one_right,one_mul,BSDFermatCubicCoefficients.coeff]
    decide +kernel
  have cp : d.Coprime 2 := Nat.coprime_two_right.mpr hd
  have one : jacobiSym (4:ℤ) d=1 := by
    rw [show (4:ℤ)=2^2 by decide,jacobiSym.pow_left]
    exact jacobiSym.sq_one (by change Nat.Coprime 2 d; exact cp.symm)
  simpa only [c,jacobiSym.one_right,one_mul] using
    (show c d 4=c 1 4 by simp [c,one,jacobiSym.one_right]).trans base

private theorem scale_small {d : ℕ} (hd : 512≤ d) : scale d ≤ (1/400:ℝ) := by
  have sqrt_lo : (5:ℝ)≤ Real.sqrt 27 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have dr : (512:ℝ)≤ d := by exact_mod_cast hd
  unfold scale
  apply (div_le_iff₀ (by positivity : 0< Real.sqrt 27*(d:ℝ))).mpr
  have bd := mul_le_mul_of_nonneg_right sqrt_lo (show 0≤(d:ℝ) by positivity)
  linarith [Real.pi_lt_d2]

private theorem majorant_floor {a : ℕ → ℤ} (ha : a 4= -2) {q : ℚ} (hq : 19/20≤ q)
    (hq1 : q<1) {M : ℕ} (hM : 0< M) : (3/32:ℚ) ≤ majorant a q M := by
  have hq0 : 0≤ q := by linarith
  have floor4 : (19/20:ℚ)^4≤ q^4 := pow_le_pow_left₀ (by norm_num) hq _
  unfold majorant
  have nonneg (n : ℕ) : 0≤(max 0 (-a n):ℚ)*q^n/(n:ℚ)^2 := by positivity
  by_cases h4 : 4< M
  · have head := Finset.single_le_sum (fun n (_ : n∈Finset.range M) ↦ nonneg n) (Finset.mem_range.mpr h4)
    rw [ha] at head
    norm_num at head
    have tail : 0≤3*q^M/((M:ℚ)*(1-q)) := by positivity
    linarith
  · have hi : M≤4 := by omega
    have hm : (M:ℚ)≤4 := by exact_mod_cast hi
    have hs : 0<(M:ℚ) := by exact_mod_cast hM
    have le := pow_le_pow_of_le_one hq0 hq1.le hi
    have den : (M:ℚ)*(1-q) ≤ 4 := by
      calc _ ≤ (M:ℚ)*1 := mul_le_mul_of_nonneg_left (by linarith) hs.le
           _ ≤ 4 := by simpa using hm
    have tail : (3/32:ℚ) ≤ 3*q^M/((M:ℚ)*(1-q)) := by
      apply (le_div_iff₀ (mul_pos hs (sub_pos.mpr hq1))).mpr
      linarith
    exact le_add_of_nonneg_of_le (Finset.sum_nonneg (fun n _ ↦ nonneg n)) tail

/-- For d ≥ 512 no truncation length and no enclosing interval for the scale
can satisfy the sufficient inequality of positive_of_check. -/
theorem fails_from_512 {d : ℕ} (hd : Odd d) (h512 : 512≤ d) (M : ℕ) (hM : 0< M)
    (l u : ℚ) (hl : 0< l) (hlk : (l:ℝ)≤ scale d) (hku : scale d≤(u:ℝ)) (hu : u≤1) :
    ¬ majorant (c d) (1/(1+l)) M <
      l*(3/2)*(9*(1-u)^21+7*(1-u)^55+9*(1-u)^149) := by
  have hl' : l≤1/400 := (Rat.cast_le (K:=ℝ)).mp (by push_cast; exact hlk.trans (scale_small h512))
  have hpos : 0<1+l := by linarith
  have hq : (19/20:ℚ)≤1/(1+l) := (le_div_iff₀ hpos).mpr (by linarith)
  have hq1 : 1/(1+l)<1 := (div_lt_one hpos).mpr (by linarith)
  have floor := majorant_floor (fourth hd) hq hq1 hM
  have lu : l≤ u := by exact_mod_cast hlk.trans hku
  have small (j : ℕ) : (1-u)^j≤1 := pow_le_one₀ (by linarith) (by linarith)
  have wt : 9*(1-u)^21+7*(1-u)^55+9*(1-u)^149≤25 := by linarith [small 21,small 55,small 149]
  exact not_lt_of_ge ((mul_le_mul_of_nonneg_left wt (by positivity : 0≤ l*(3/2))).trans
    ((by linarith : l*(3/2)*25 ≤ 3/32).trans floor))

open BSDSecondIntegral MeasureTheory Set in
/-- Changing variables and comparing the logarithms preserves a full factor
of m in the second-moment kernel for every real dilation m ≥ 1. -/
theorem kernel_dilation {k m : ℝ} (hk : 0< k) (hm : 1≤ m) : m*J (m*k) ≤ J k := by
  have hpos : 0< m := by linarith
  let g := fun t : ℝ ↦ Real.exp (-k*t)*Real.log (t/m)^2
  let f := fun t : ℝ ↦ Real.exp (-k*t)*Real.log t^2
  have sub : Ioi m ⊆ Ioi (1:ℝ) := Ioi_subset_Ioi hm
  have hle (t : ℝ) (ht : t∈Ioi m) : g t ≤ f t := by
    have ht' : m< t := ht
    have a : 1≤ t/m := (one_le_div hpos).mpr ht'.le
    have b : t/m≤ t := div_le_self (by linarith) hm
    have lg := Real.log_le_log (by linarith : 0< t/m) b
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg a) lg 2) (Real.exp_pos _).le
  have hi : IntegrableOn f (Ioi 1) := BSDSecondIntegral.integrable hk
  have hg : IntegrableOn g (Ioi m) := by
    apply (hi.mono_set sub).mono' (by dsimp [g]; fun_prop)
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
    rw [Real.norm_of_nonneg (by dsimp [g]; positivity : 0≤ g t)]; exact hle t ht
  have eq := integral_comp_mul_left_Ioi' g 1 hpos
  have val (t : ℝ) : g (m*t)=Real.exp (-(m*k)*t)*Real.log t^2 := by
    dsimp [g]; rw [mul_div_cancel_left₀ _ hpos.ne']; ring_nf
  simp only [val,smul_eq_mul,mul_one] at eq
  change m*(∫ t in Ioi (1:ℝ), Real.exp (-(m*k)*t)*(Real.log t)^2) ≤ _
  rw [eq]
  exact (setIntegral_mono_on hg (hi.mono_set sub) measurableSet_Ioi hle).trans
    (setIntegral_mono_set hi (ae_of_all _ (fun t ↦ by dsimp [f]; positivity)) sub.eventuallyLE)

open BSDSecondIntegral in
/-- Together, the first and fourth coefficients retain at least half of the
first term in the second moment for every odd twist and every positive scale. -/
theorem first_fourth {d : ℕ} (hd : Odd d) {k : ℝ} (hk : 0< k) :
    J k/2 ≤ (c d 1:ℝ)*J k+(c d 4:ℝ)*J (4*k) := by
  rw [BSDFermatTwistParity.first,fourth hd]; push_cast
  linarith [kernel_dilation (m:=4) hk (by norm_num)]


end
end BSDFermatMomentObstruction

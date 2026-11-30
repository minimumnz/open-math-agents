import BSDNormalizedTwists

/-! The exact magnitude of the canonical central value in units of the
level-32 base period, for odd and even squarefree twists of positive sign. -/
namespace BSDCentralMagnitude
noncomputable section
open BSDJacobiPeriods BSDCuspEvaluator BSDIteratedBirch BSDCentralValueAlgorithm OMABL Complex

theorem prime_gauss {p : ℕ} [Fact p.Prime] (h : p≠2) : ‖leadB_G p‖^2=(p:ℝ) := by
  have hn : BSDPrimeGauss.chi p ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α:=ℂ))).mpr
      (quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n]))
  have hd := gaussSum_sq hn ((quadraticChar_isQuadratic (ZMod p)).comp _) (ZMod.isPrimitive_stdAddChar p)
  have hm : ‖BSDPrimeGauss.chi p (-1)‖=1 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1:ZMod p)≠0)) with hh|hh <;>
      change ‖((quadraticChar (ZMod p) (-1):ℤ):ℂ)‖=1 <;> rw [hh] <;> norm_num
  have H := congrArg (fun z : ℂ ↦ ‖z‖) hd
  rw [BSDCuspTwist.gauss_eq]; simpa [BSDPrimeGauss.gauss,norm_pow,norm_mul,hm] using H

theorem factor_norm (ps : List ℕ) (ho : oddPrimes ps) : ‖gaussFactor ps‖^2=(ps.prod:ℝ) := by
  induction ps with
  | nil => simp [gaussFactor]
  | cons p ps ih =>
    obtain ⟨hp,h2⟩ := ho p (by simp)
    have : Fact p.Prime := ⟨hp⟩
    change ‖gauss p*gaussFactor ps‖^2=((p*ps.prod:ℕ):ℝ)
    rw [gauss,dif_pos hp,norm_mul,mul_pow,prime_gauss h2,ih (fun q hq ↦ ho q (by simp [hq])),Nat.cast_mul]

private theorem symbol_norm {n : ℕ} (hs : Squarefree n) (r : ℚ) :
    ‖(symbol n r:ℂ)‖^2=‖(sumAt n r:ℂ)‖^2 := by
  have prod := Nat.prod_primeFactorsList hs.ne_zero
  have hsq : Squarefree n.primeFactorsList.prod := by rwa [prod]
  have H := flatten n.primeFactorsList (fun _ ↦ Nat.prime_of_mem_primeFactorsList) hsq r
  rw [prod] at H
  change sumAt n r=(twistSign n.primeFactorsList:GaussianInt)*symbol n r at H
  rw [H,GaussianInt.toComplex_mul,norm_mul,mul_pow]
  rcases sq_eq_one_iff.mp (twistSign_sq _ hsq) with h|h <;> rw [h] <;> simp

private theorem coords (z : GaussianInt) : ‖(z:ℂ)‖^2=(z.re:ℝ)^2+(z.im:ℝ)^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← GaussianInt.intCast_re,← GaussianInt.intCast_im]; ring

/-- For an odd parameter, sqrt(N) times the absolute central value equals
the base period times the absolute integer certificate. -/
theorem odd_magnitude {n : ℕ} (hs : Squarefree n) (h8 : n%8=1 ∨ n%8=3) :
    Real.sqrt n * ‖BSDPrimeAbel.canonical n 1‖=leadB_omega0*|((integerCertificate n:ℤ):ℝ)| := by
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  have H := congrArg (fun z : ℂ ↦ ‖z‖^2) (odd_identity hs ho h8)
  have hG := factor_norm n.primeFactorsList (of_factors ho)
  rw [Nat.prod_primeFactorsList hs.ne_zero] at hG
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos leadB_omega0_pos,hG,symbol_norm hs,coords] at H
  have hh : ((integerCertificate n:ℤ):ℝ)^2=((sumAt n 0).re:ℝ)^2+((sumAt n 0).im:ℝ)^2 := by
    unfold integerCertificate
    rw [if_neg (by omega),if_neg (by omega),← coord_sum]
    obtain h|h := h8
    · have h4 : n%4=1 := by omega
      simp [coord,h4,(odd_components ho).1 h4]
    · have h4 : n%4=3 := by omega
      simp [coord,h4,(odd_components ho).2 h4]
  rw [← hh] at H
  have h₁ : 0≤ Real.sqrt n*‖BSDPrimeAbel.canonical n 1‖ := by positivity
  have h₂ : 0≤ leadB_omega0*|((integerCertificate n:ℤ):ℝ)| := mul_nonneg leadB_omega0_pos.le (abs_nonneg _)
  apply (sq_eq_sq₀ h₁ h₂).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,sq_abs]; exact H.symm

/-- For an even parameter 2n of positive sign there is a factor of two at
the eighth translate. -/
theorem even_magnitude {n : ℕ} (hs : Squarefree n) (h4 : n%4=1) :
    Real.sqrt (2*n) * ‖BSDEvenTwistMellin.canonical n 1‖=2*leadB_omega0*|((integerCertificate (2*n):ℤ):ℝ)| := by
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  have H := congrArg (fun z : ℂ ↦ ‖z‖^2) (even_identity hs ho h4)
  have hG := factor_norm n.primeFactorsList (of_factors ho)
  rw [Nat.prod_primeFactorsList hs.ne_zero] at hG
  have hphase : ‖BSDEighthTranslate.phase‖=1 := by
    simp [BSDEighthTranslate.phase,leadB_e,Complex.norm_exp,Complex.mul_re]
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos leadB_omega0_pos,hG,hphase,
    mul_one,symbol_norm hs,coords,← even_components h4] at H
  have hc : integerCertificate (2*n)=(sumAt n (1/8)).re := by
    unfold integerCertificate
    rw [if_neg (by omega),if_pos (by omega),Nat.mul_div_cancel_left _ (by decide),← coord_sum]; rfl
  rw [← hc] at H
  have h₁ : 0≤ Real.sqrt (2*n)*‖BSDEvenTwistMellin.canonical n 1‖ := by positivity
  have h₂ : 0≤ 2*leadB_omega0*|((integerCertificate (2*n):ℤ):ℝ)| :=
    mul_nonneg (mul_nonneg (by norm_num) leadB_omega0_pos.le) (abs_nonneg _)
  apply (sq_eq_sq₀ h₁ h₂).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,sq_abs]
  linear_combination -2*H

private theorem divisor_pos (n : ℕ) : 0<(BSDNormalizedTwists.divisor n:ℝ) := by
  unfold BSDNormalizedTwists.divisor; split <;> positivity

private theorem below_divisor {n : ℕ} (hs : Squarefree n) :
    |((integerCertificate n:ℤ):ℝ)|<(BSDNormalizedTwists.divisor n:ℝ) ↔ integerCertificate n=0 := by
  have hd := divisor_pos n
  have he := BSDNormalizedTwists.recover_certificate hs
  rw [← he,Int.cast_mul,abs_mul,abs_of_pos hd,mul_lt_iff_lt_one_right hd]
  have hi : (BSDNormalizedTwists.divisor n:ℤ)≠0 := by exact_mod_cast hd.ne'
  rw [mul_eq_zero,or_iff_right hi]
  exact_mod_cast (show |BSDNormalizedTwists.normalizedCertificate n| < 1 ↔ BSDNormalizedTwists.normalizedCertificate n=0 from by rw [abs_lt]; omega)

theorem odd_gap {n : ℕ} (hs : Squarefree n) (h8 : n%8=1 ∨ n%8=3) :
    Real.sqrt n*‖BSDPrimeAbel.canonical n 1‖ < leadB_omega0*(BSDNormalizedTwists.divisor n:ℝ) ↔
      integerCertificate n=0 := by
  rw [odd_magnitude hs h8,mul_lt_mul_iff_right₀ leadB_omega0_pos,below_divisor hs]

theorem even_gap {n : ℕ} (hs : Squarefree n) (h4 : n%4=1) :
    Real.sqrt (2*n)*‖BSDEvenTwistMellin.canonical n 1‖ < 2*leadB_omega0*(BSDNormalizedTwists.divisor (2*n):ℝ) ↔
      integerCertificate (2*n)=0 := by
  have hco : Nat.Coprime 2 n := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  rw [even_magnitude hs h4,mul_lt_mul_iff_right₀ (mul_pos (by norm_num) leadB_omega0_pos),
    below_divisor ((Nat.squarefree_mul hco).mpr ⟨Nat.prime_two.squarefree,hs⟩)]

/-- A strict bound at the central point. For the three residue classes with
negative root number, the functional equation already supplies vanishing. -/
def WithinGap (N : ℕ) : Prop :=
  if N%8=5 ∨ N%8=6 ∨ N%8=7 then True
  else if N%2=0 then
    Real.sqrt (N:ℝ)*‖BSDEvenTwistMellin.canonical (N/2) 1‖ <
      2*leadB_omega0*(BSDNormalizedTwists.divisor N:ℝ)
  else Real.sqrt (N:ℝ)*‖BSDPrimeAbel.canonical N 1‖ <
      leadB_omega0*(BSDNormalizedTwists.divisor N:ℝ)

theorem withinGap_iff {N : ℕ} (hs : Squarefree N) :
    WithinGap N ↔ integerCertificate N=0 := by
  unfold WithinGap
  split_ifs with hz he
  · simp [integerCertificate,hz]
  · have hn : 2*(N/2)=N := by omega
    have h4 : ¬4∣N := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    have hh := even_gap (hs.squarefree_of_dvd (show N/2∣N from ⟨2,by omega⟩)) (by omega)
    have hc : 2*((N/2:ℕ):ℝ)=(N:ℝ) := by exact_mod_cast hn
    rwa [hc,hn] at hh
  · exact odd_gap hs (by omega)

theorem arithmetic_iff_gap :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H2 ↔
    ∀ r s : ℤ, 0<s → s<r → WithinGap (BSDTriangleSymbol.areaClass r s) := by
  rw [arithmetic_iff_integer]
  exact forall_congr' fun r ↦ forall_congr' fun s ↦ forall_congr' fun hs ↦
    forall_congr' fun hr ↦ (withinGap_iff (squarefree_areaClass hs hr)).symm

end
end BSDCentralMagnitude

import BSDFermatSignedCriterion
import BSDSignedSplineScan
import BSDFermatCentralEnclosure
import BSDFermatCoefficientTable
import BSDFermatSieveExamples

/-! A small unconditional verification and the explicit finite tests for the
polynomial twist with squarefree parameter 10569109. -/
namespace BSDFermatSignedExamples
open BSDFermatSignedCriterion BSDFermatTwistParity BSDFermatSecondOrderTest BSDFermatCoefficientTable
open BSDFermatCentralTest BSDFermatTwistTheta BSDMordellScaling BSDSignedSplineScan
open WeierstrassCurve.Affine

def table (d B : ℕ) (n : ℕ) : ℤ := jacobiSym n d * entry (base B) n

theorem table_correct {d B n : ℕ} (h : 4*n<3*(B+1)^2) : table d B n=c d n := by
  rw [table,base_correct B n h,c]

private theorem margin {d A B N P R : ℕ} (hd : 84≤d) (hn : d*BSDFermatMomentCutoff.blocks d≤N+1)
    (small : 4*(A+1)≤d) (large : 4*d≤B+1) (hab : A<B) (hbn : B<N) (hp : 0<P)
    (rad : 4*N<3*(R+1)^2) (h : accepts P A B N (fun j ↦ table d R (j+1))=true) :
    1/8 ≤ BSDFermatTwistTheta.scale d * second d := by
  have eq := BSDSignedSplineScan.congr (P:=P) (A:=A) (B:=B) (N:=N)
    (a:=fun j ↦ table d R (j+1)) (b:=fun j ↦ c d (j+1)) fun i hi ↦ table_correct (by omega)
  unfold accepts at h
  rw [eq] at h
  obtain ⟨fl,cost⟩ := accepted h
  exact positive_margin hd hn small large hab hbn hp fl cost

private theorem rank229 : Module.finrank ℤ (E 229).Point=2 := by
  have prime : Nat.Prime 229 := by norm_num
  have upper := BSDFermatRankDivisibility.rank_bound (D:=229) (by decide) prime.squarefree
  rw [show BSDFermatTwistPowers.count (229:ℤ).natAbs=1 by decide +kernel] at upper
  apply (show Module.finrank ℤ (E 229).Point≤2 by simpa using upper).antisymm
  let b : ℤ := 140072847696
  let := elliptic (b:=(b:ℚ)) (by norm_num [b])
  have eq := BSDMordellScaling.scale (b:=((16*(229:ℤ)^3:ℤ):ℚ)) (c:=(b:ℚ)) (u:=3) (by norm_num) (by norm_num [b])
  change 2 ≤ Module.finrank ℤ (curve ((16*(229:ℤ)^3:ℤ):ℚ)).toAffine.Point
  rw [eq.toIntLinearEquiv.finrank_eq]
  exact BSDMordellRankWitness.integral_rank_two (b:=b) (x:=-4580) (y:=209764)
    (X:=32976) (Y:=5663628) (p:=19) (q:=5) (by decide +kernel) (by decide +kernel)
    (by norm_num [b]) (by norm_num [b]) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem scan229 : accepts (2^35) 56 916 2977 (fun j ↦ table 229 63 (j+1))=true := by
  have eq := BSDSignedSplineScan.congr (P:=2^35) (A:=56) (B:=916) (N:=2977)
    (a:=fun j ↦ table 229 63 (j+1)) (b:=fun j ↦ twisted 229 (base 63) (j+1)) (by
      intro j hj
      have h : 4*(j+1)<3*(63+1)^2 := by omega
      exact (table_correct h).trans (correct (by norm_num : Nat.Prime 229) _ _ h).symm)
  unfold accepts; rw [eq]; decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 16000000 in
theorem weakBSD_229 : NumberField.WeakBSD (E 229) := by
  have p : Nat.Prime 229 := by norm_num
  have w := margin (d:=229) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) scan229
  apply (weakBSD_rank_two_iff (D:=229) (by decide) p.squarefree
    (BSDMordellPrior.OMAF36.leadF2_prime_factors p (by decide)) (by decide) rank229).mpr
  refine ⟨by decide +kernel,?_⟩
  intro e; change second 229=0 at e; rw [e,mul_zero] at w; norm_num at w

abbrev control := 10569109
abbrev cutoff := 310000000
abbrev radius := 20330
abbrev centralPrecision := 4503599627370496

private theorem bracket :
    1-(515251642:ℝ)/centralPrecision ≤ Real.exp (-BSDFermatTwistTheta.scale control) ∧
    Real.exp (-BSDFermatTwistTheta.scale control) ≤ 1-(515251582:ℝ)/centralPrecision := by
  have sl : (5.196152422706631880:ℝ)≤Real.sqrt 27 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have su : Real.sqrt 27 ≤ (5.196152422706631881:ℝ) := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have rp : 0<Real.sqrt 27 := by positivity
  have lo : (515251582:ℝ)/(centralPrecision-515251582)≤BSDFermatTwistTheta.scale control := by
    unfold BSDFermatTwistTheta.scale
    apply (le_div_iff₀ (by positivity)).mpr
    norm_num [centralPrecision,control] at *
    linarith only [Real.pi_gt_d20,su]
  have hi : BSDFermatTwistTheta.scale control≤(515251642:ℝ)/centralPrecision := by
    unfold BSDFermatTwistTheta.scale
    apply (div_le_iff₀ (by positivity)).mpr
    norm_num [centralPrecision,control] at *
    linarith only [Real.pi_lt_d20,sl]
  constructor
  · linarith only [hi,Real.add_one_le_exp (-BSDFermatTwistTheta.scale control)]
  · rw [Real.exp_neg,←one_div]
    calc 1/Real.exp (BSDFermatTwistTheta.scale control) ≤ 1/(1+(515251582:ℝ)/(centralPrecision-515251582)) := by
           apply one_div_le_one_div_of_le (by norm_num [centralPrecision]); linarith only [lo,Real.add_one_le_exp (BSDFermatTwistTheta.scale control)]
         _ ≤ _ := by norm_num [centralPrecision]

private theorem away_control : BSDFermatTwistCoefficients.Away control := by
  intro p hp hd; by_contra! small
  have lower := hp.two_le
  have ne : p≠4 := fun e ↦ (by decide : ¬Nat.Prime 4) (e ▸ hp)
  rcases (show p=2 ∨ p=3 by omega) with rfl|rfl
  · exact (by decide : ¬2 ∣ control) hd
  · exact (by decide : ¬3 ∣ control) hd

/-- The hypotheses are finite integer tests on an explicit coefficient table. -/
theorem weakBSD_of_control_checks
    (spl : accepts (2^40) 1000 (10*control) cutoff (fun j ↦ table control radius (j+1))=true)
    (low : (-138000000:ℤ)≤BSDFixedHorner.run centralPrecision 515251582 515251642 (table control radius) 1 cutoff)
    (high : (-138000000:ℤ)≤BSDFixedHorner.run centralPrecision 515251582 515251642 (fun n ↦ -table control radius n) 1 cutoff) :
    NumberField.WeakBSD (E (control:ℤ)) := by
  have h (n : ℕ) (_ : 1≤n) (hn : n<1+cutoff) : table control radius n=c control n :=
    table_correct (by unfold cutoff at hn; norm_num [radius]; omega)
  rw [BSDFixedHorner.congr h] at low
  rw [BSDFixedHorner.congr (a:=fun n ↦ -table control radius n) (b:=fun n ↦ -c control n)
    (fun i lo hi ↦ congrArg Neg.neg (h i lo hi))] at high
  have sf : Squarefree control := by decide +kernel
  have z := BSDFermatCentralEnclosure.score_zero (E:=138000000) sf away_control (by decide)
    (by decide) (by decide) (by decide) bracket.1 bracket.2 low high (by norm_num [control,centralPrecision])
  have q := margin (d:=control) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) spl
  apply (weakBSD_rank_two_iff (D:=(control:ℤ)) (by decide) sf away_control (by decide) BSDFermatSieveExamples.rank_five).mpr
  refine ⟨z,?_⟩; intro e
  change second control=0 at e
  rw [e,mul_zero] at q; norm_num at q

end BSDFermatSignedExamples

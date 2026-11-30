import BSDCuspEvaluator
import BSDIteratedBirch
import BSDEvenTwistMellin

/-! Exact finite central-value test for squarefree congruent-number curves. -/
namespace BSDCentralValueAlgorithm
open BSDIteratedBirch BSDCuspEvaluator BSDReflectedCusps OMABL Complex Filter
open scoped Topology

def symbol (n : ℕ) (r : ℚ) : GaussianInt := transform evaluate n.primeFactorsList r

private theorem cast_transform (ps : List ℕ) (r : ℚ) :
    ((transform evaluate ps r:GaussianInt):ℂ)=transform value ps r := by
  induction ps generalizing r with
  | nil => exact correct r
  | cons p ps ih =>
    simp only [transform]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [map_mul,map_intCast,ih]

/-- The integer symbol divided by its finite Gauss factor gives the actual radial limit
at every rational cusp of every odd twist. -/
theorem radial {n : ℕ} (ho : Odd n) (r : ℚ) :
    Tendsto (fun t : ℝ ↦ gaussFactor n.primeFactorsList*leadB_F (leadB_tw n) ((t:ℂ)*I+(r:ℂ)))
      (𝓝[>] 0) (𝓝 ((leadB_omega0:ℂ)*(symbol n r:ℂ))) := by
  have H := transform_limit (fun r ↦ (leadB_omega0:ℂ)*value r)
    (fun (t:ℝ) (r:ℚ) ↦ leadB_F leadB_c ((t:ℂ)*I+(r:ℂ)))
    (fun r ↦ by simpa only [add_comm ((_:ℂ)*I),Complex.ofReal_ratCast] using (good r).1)
    n.primeFactorsList r
  rw [transform_smul,← cast_transform] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [Nat.prod_primeFactorsList ho.pos.ne'] using
    birch_list n.primeFactorsList (of_factors ho) ((t:ℂ)*I) (by simpa using ht) r

theorem odd_identity {n : ℕ} (hs : Squarefree n) (ho : Odd n) (h8 : n%8=1 ∨ n%8=3) :
    (leadB_omega0:ℂ)*(symbol n 0:ℂ)=gaussFactor n.primeFactorsList*BSDPrimeAbel.canonical n 1 := by
  have H := radial ho 0
  simp only [Rat.cast_zero,add_zero] at H
  rw [BSDCuspTwist.central_eq_omega hs ho h8]
  exact tendsto_nhds_unique H ((leadB_tendsto_F_axis (leadB_tw_bound n) (leadB_kappa_p_pos ho.pos)
    (leadB_kappa_p_sq ho.pos) (BSDPrimeAbel.even_theta hs ho h8)).const_mul _)

theorem even_identity {n : ℕ} (hs : Squarefree n) (ho : Odd n) (h4 : n%4=1) :
    (leadB_omega0:ℂ)*(symbol n (1/8):ℂ)=
      (gaussFactor n.primeFactorsList*BSDEighthTranslate.phase)*BSDEvenTwistMellin.canonical n 1 := by
  have H := radial ho (1/8)
  have G := (BSDEvenTwistMellin.axis hs ho h4).const_mul (gaussFactor n.primeFactorsList*BSDEighthTranslate.phase)
  apply tendsto_nhds_unique _ G
  convert H using 1
  funext t
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,BSDEighthTranslate.translate,mul_assoc]

private theorem nonzero_iff {z : GaussianInt} {G L : ℂ} (hG : G≠0) (h : (leadB_omega0:ℂ)*(z:ℂ)=G*L) :
    z≠0 ↔ L≠0 := by
  have hω := Complex.ofReal_ne_zero.mpr leadB_omega0_pos.ne'
  have hc : (z:ℂ)=0 ↔ z=0 := GaussianInt.toComplex_injective.eq_iff' GaussianInt.toComplex_zero
  simpa only [mul_ne_zero_iff,hω,hG,true_and,ne_eq,hc,not_false_eq_true] using congrArg (fun w : ℂ ↦ w≠0) h |>.to_iff

/-- This is executable on an arbitrary input. For squarefree input it decides whether
the Hasse–Weil continuation has order zero at one. -/
def orderZero (N : ℕ) : Bool :=
  if N%8=5 ∨ N%8=6 ∨ N%8=7 then false
  else if N%2=0 then decide (symbol (N/2) (1/8)≠0) else decide (symbol N 0≠0)

theorem correct_order {N : ℕ} (hs : Squarefree N) (L : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve N) L) :
    orderZero N=true ↔ meromorphicOrderAt L 1=0 := by
  unfold orderZero
  split_ifs with h h2
  · have ⟨k,hk,hp⟩ := OMARN.leadN_congruentNumber_order_parity N hs L hL
    have ho := hp.mpr h
    simp only [false_iff,hk]
    exact_mod_cast (show k≠0 from fun he ↦ by simp [he] at ho)
  · let n := N/2
    have hn : 2*n=N := by dsimp [n]; omega
    have h4d : ¬4∣N := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    have h4 : n%4=1 := by dsimp [n]; omega
    have ho : Odd n := Nat.odd_iff.mpr (by omega)
    have hsq : Squarefree n := hs.squarefree_of_dvd ⟨2,by rw [← hn]; ring⟩
    obtain ⟨hd,hM⟩ := BSDEvenTwistMellin.continuation hsq ho h4
    rw [← hn] at hL
    rw [← meromorphicOrderAt_congr (hM.unique hL 1)]
    simp only [decide_eq_true_eq]
    exact (nonzero_iff (mul_ne_zero (gauss_ne (of_factors ho)) BSDEighthTranslate.phase_ne_zero)
      (even_identity hsq ho h4)).trans (hd.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.symm
  · have ho : Odd N := Nat.odd_iff.mpr (by omega)
    have h8 : N%8=1 ∨ N%8=3 := by omega
    obtain ⟨hd,hM⟩ := BSDPrimeAbel.continuation_even hs ho h8
    rw [← meromorphicOrderAt_congr (hM.unique hL 1)]
    simp only [decide_eq_true_eq]
    exact (nonzero_iff (gauss_ne (of_factors ho)) (odd_identity hs ho h8)).trans
      (hd.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.symm

theorem weakBSD_of_rank_zero {N : ℕ} (hs : Squarefree N)
    (hr : Module.finrank ℤ (BSDRankSampling.congruentCurve N).Point=0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankSampling.congruentCurve N) ↔ orderZero N=true := by
  constructor
  · rintro ⟨L,hL,H⟩; apply (correct_order hs L hL).mpr; rw [H,hr]; rfl
  · intro h
    obtain ⟨L,_,_,hL,_⟩ := OMATW.hasseWeil_congruentNumberCurve N hs
    refine ⟨L,hL,?_⟩; rw [hr]; exact (correct_order hs L hL).mp h
end BSDCentralValueAlgorithm

import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1
import BSDTunnellConclusion

/-! The three analytic components of project reduction 149095. The fourth
component is the separate standalone affine-geometric proof. -/

namespace BSDNormalizationForEuler
open WeierstrassCurve BSDCuspEvaluator BSDIteratedBirch BSDCentralValueAlgorithm BSDRankSampling

private def cuspStep (previous : ℤ → ℕ → GaussianInt) (x : ℤ) (d : ℕ) : GaussianInt :=
  let k := (2*x + d) / (2*d)
  let b := x - k*d
  J ^ (k % 4).toNat * (if b = 0 then 1 else if 2*b = -(d : ℤ) then 1-J
    else 1 - previous (if b < 0 then d else -(d : ℤ)) (2*b.natAbs))

private def pair (fuel : ℕ) := Nat.rec (motive := fun _ ↦ ℤ → ℕ → GaussianInt)
  (fun _ _ ↦ 0) (fun _ previous ↦ cuspStep previous) fuel

private theorem pair_eq (fuel : ℕ) : pair fuel = evaluatePair fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => change cuspStep (pair fuel) = _; rw [ih]; rfl

private def base (r : ℚ) := pair r.den (4*r.num) r.den
private theorem base_eq : base = evaluate := by
  funext r; exact congrFun (congrFun (pair_eq _) _) _

private def twist (p : ℕ) (f : ℚ → GaussianInt) (r : ℚ) :=
  ∑ a : Fin p, (weight p a.val : GaussianInt) * f (r + (a.val : ℚ)/p)

private theorem fold_eq (ps : List ℕ) : ps.foldr twist base = transform evaluate ps := by
  induction ps with
  | nil => exact base_eq
  | cons p ps ih => rw [List.foldr_cons, ih]; rfl

private def certificate (n : ℕ) : GaussianInt :=
  if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then 0
  else if n % 2 = 0 then (n/2).primeFactorsList.foldr twist base (1/8)
  else n.primeFactorsList.foldr twist base 0

private theorem certificate_nonzero (n : ℕ) : certificate n ≠ 0 ↔ orderZero n = true := by
  unfold certificate orderZero symbol
  simp only [fold_eq]
  split_ifs <;> simp

theorem normalization : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro n hn hsym
  change certificate n ≠ 0 at hsym
  have ho := (certificate_nonzero n).mp hsym
  have hn4 : ¬ 4 ∣ n := Nat.squarefree_iff_prime_squarefree.mp hn 2 Nat.prime_two
  have hsign : ¬ (n%8=5 ∨ n%8=6 ∨ n%8=7) := by
    intro h
    simp [orderZero,h] at ho
  refine ⟨by omega, ?_⟩
  obtain ⟨L,k,hD,hL,_⟩ := OMATW.hasseWeil_congruentNumberCurve n hn
  refine ⟨L,⟨fun z _ ↦ hD.analyticAt z, fun x hx ↦ ?_⟩,?_⟩
  · rw [hL.2 x (by change 3/2 < x; linarith)]
    exact BSDTunnellEuler.hasProd hn x hx
  · exact (hD.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp ((correct_order hn L hL).mp ho)
end BSDNormalizationForEuler

namespace BSDTunnellSubmissionSteps
theorem even_vanishing : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1.H2 := VerifiedCW.CW_T_R1_H2

open BSDQuarticInfinite8
section
private def affineEquiv (n : ℕ) (hn : n ≠ 0) :
    (curve (n:ℚ)).Point ≃ Option {p : ℚ × ℚ // p.2^2 = p.1^3 - (n:ℚ)^2*p.1} := by
  have hr : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  letI := elliptic hr
  exact ((curve (n:ℚ)).pointEquiv).trans
    (Equiv.subtypeEquivProp (by funext xy; exact propext eqn)).optionCongr

end
open BSDQuarticInfinite8 BSDRankSampling BSDCentralValueAlgorithm

open Filter Set Complex
open scoped Topology

private theorem entire_unique {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ) (hg : AnalyticOnNhd ℂ g univ)
    (B : ℝ) (h : ∀ x : ℝ, B<x → f x = g x) : f = g := by
  let a : ℝ := B+1
  have hm : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] a) (𝓝[≠] (a:ℂ)) := by
    exact continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (fun _ _ => by simp_all)
  apply hf.eq_of_frequently_eq hg (hm.frequently ?_)
  apply Filter.Eventually.frequently
  filter_upwards [(eventually_gt_nhds (show B<a by dsimp [a]; linarith)).filter_mono nhdsWithin_le_nhds] with x hx
  exact h x hx

theorem odd_vanishing : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1.H3 := by
  intro n hn hmod hlarge hinf L hL
  have hEll := elliptic (m:=(n:ℚ)) (by exact_mod_cast hn.ne_zero)
  letI : Infinite {p : ℚ × ℚ // p.2^2 = p.1^3 - (n:ℚ)^2*p.1} := hinf.to_subtype
  have hInfty : Infinite (curve (n:ℚ)).Point :=
    Infinite.of_injective (affineEquiv n hn.ne_zero).symm (affineEquiv n hn.ne_zero).symm.injective
  have hfg : Module.Finite ℤ (curve (n:ℚ)).Point :=
    Module.Finite.iff_addGroup_fg.mpr WeierstrassCurve.Affine.fg_point_of_numberField
  obtain ⟨P,hP⟩ := (not_isAddTorsion_iff _).mp (show ¬ IsAddTorsion (curve (n:ℚ)).Point from
    fun ht ↦ (not_finite_iff_infinite.mpr hInfty) (Module.finite_of_fg_torsion _ (isAddTorsion_iff_isTorsion_int.mp ht)))
  have odd : Odd n := Nat.odd_iff.mpr (by omega)
  obtain ⟨q,hq⟩ := BSDTunnellPeriods.odd_central_rational hn hmod
  obtain ⟨hd,hcan⟩ := BSDPrimeAbel.continuation_even hn odd hmod
  have ceq : L = BSDPrimeAbel.canonical n := by
    apply entire_unique hL.1 (fun z _ ↦ hd.analyticAt z) 2
    intro x hx
    apply (hL.2 x hx).unique
    rw [hcan.2 x (by change 3/2 < x; linarith)]
    exact BSDTunnellEuler.hasProd hn x hx
  rw [ceq]
  have tr := VerifiedCW.CW_T_R1_H2_R1_H2_R1_H1 n (by omega) L hL.1 hL.2
  rw [ceq,hq] at tr
  have v := VerifiedCW.OddCWT_R1_H2_R1_H2_R1_H2 n (by omega) ⟨odd,hn,by omega⟩ hlarge P hP q tr
  simp [hq,v]


end BSDTunnellSubmissionSteps

import BSDCentralValueAlgorithm
import BSDModelInvariance
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1

/-! Apply the central-value test to the exact analytic hypothesis of the public reduction. -/
namespace BSDCentralReductionCertificate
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

theorem analytic : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H1 := by
  unfold OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H1
  dsimp only
  intro n v L hn hL h0
  change certificate n ≠ 0
  apply (certificate_nonzero n).mpr
  have hn0 : NeZero n := ⟨hn.ne_zero⟩
  have curve_eq : (⟨0, 0, 0, -(n : ℚ)^2, 0⟩ : WeierstrassCurve ℚ) = congruentCurve n := by
    unfold congruentCurve; push_cast; rfl
  rw [curve_eq] at hL
  have equalSeries : (v • congruentCurve n).LSeries = (congruentCurve n).LSeries := by
    unfold WeierstrassCurve.LSeries; rw [BSDModelInvariance.LFunction_change]
  exact (correct_order hn L ⟨hL.1, fun s hs ↦ (hL.2 s hs).trans (congrFun equalSeries s)⟩).mpr h0

/-- The arithmetic hypothesis is equivalent to vanishing of the executable test on
the squarefree area of every primitive triangle outside the ordered family. -/
theorem arithmetic_iff :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H2 ↔
    ∀ n : ℕ, Squarefree n →
      (¬ ((∀ p ∈ n.primeFactors, p % 8 = 3) ∧
        ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p < q → IsSquare (p : ZMod q))) →
      ∀ r s w : ℤ, 0 < s → s < r → IsCoprime r s → Odd (r-s) →
        r*s*(r-s)*(r+s) = (n : ℤ)*w^2 → orderZero n = false := by
  unfold OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H2
  dsimp only
  constructor <;> intro h n hn hfamily r s w hs hsr hc ho he
  · have H : certificate n = 0 := h n hn hfamily r s w hs hsr hc ho he
    cases hval : orderZero n with
    | false => rfl
    | true => exact ((certificate_nonzero n).mpr hval H).elim
  · change certificate n = 0
    by_contra hx
    have := (certificate_nonzero n).mp hx
    simp [h n hn hfamily r s w hs hsr hc ho he] at this

end BSDCentralReductionCertificate

import BSDLevel92PrincipalDegree
import BSDUnramifiedPrincipalDegree

/-! Weak Birch and Swinnerton-Dyer for y² = x³ − x + 1 over the rationals.
Artin reciprocity in the unramified cubic extension of ℚ(√−23) completes
the split-prime Euler coefficient comparison. -/
namespace BSDLevel92Certified
open BSDDiscriminant23Forms BSDLevel92Theta BSDRankZeroIsogenyClass
open WeierstrassCurve.Affine
noncomputable section

private theorem degree_one : BSDLevel92PrincipalDegree.PrincipalDegree :=
  @BSDUnramifiedPrincipalDegree.degree_one

theorem principal_splits (p : ℕ) [Fact p.Prime] (hp : Represents V p) :
    BSDLevel92Splitting.HasRoot p :=
  BSDLevel92PrincipalDegree.principal_splits degree_one p hp

theorem splitting (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) (good : p ≠ 23)
    (split : IsSquare (-23 : ZMod p)) :
    BSDLevel92Splitting.HasRoot p ↔ Represents V p :=
  ⟨BSDDiscriminant23PrincipalPrime.principal_of_root p odd good split, principal_splits p⟩

private instance : (short (-1) 1).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [short, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- The theta series has the curve's Euler coefficient at every prime power,
including the bad primes 2 and 23. -/
theorem prime_powers (p k : ℕ) [Fact p.Prime] :
    BSDOddThetaCoefficients.coefficient (p^k) = (short (-1) 1).LFunction (p^k) := by
  by_cases two : p = 2
  · subst p
    cases k with
    | zero => simpa using BSDOddThetaCoefficients.prefix_agrees (by decide : 1 ≤ 8)
    | succ k => exact BSDOddThetaCoefficients.elliptic_even ⟨2^k, by rw [pow_succ']⟩
  by_cases bad : p = 23
  · subst p
    simpa using BSDLevel92Away.towers k 1 (by decide)
  by_cases sq : IsSquare (-23 : ZMod p)
  · apply BSDLevel92SplitEuler.prime_powers p two bad sq _ k
    rcases BSDDiscriminant23Forms.split_prime p two sq with hv | hu
    · exact Or.inr (principal_splits p hv)
    · exact Or.inl hu
  · exact BSDLevel92PrimePowers.inert p two sq k

theorem weakBSD : NumberField.WeakBSD (short (-1) 1) :=
  BSDLevel92PrincipalDegree.weakBSD_of_principal_degree degree_one

theorem rank_and_order : Module.finrank ℤ (short (-1) 1).Point = 1 ∧
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (short (-1) 1) L ∧
      meromorphicOrderAt L 1 = 1 := by
  obtain ⟨L, hL, order⟩ := weakBSD
  have rank := BSDUnitSieveExamples.ranks_m1.2
  exact ⟨rank, L, hL, by simpa [rank] using order⟩

end
end BSDLevel92Certified

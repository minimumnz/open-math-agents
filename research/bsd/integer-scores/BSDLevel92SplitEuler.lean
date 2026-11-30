import BSDDiscriminant23PrincipalPrime
import BSDLevel92Splitting
import BSDLevel92PrimePowers

/-! Exact Euler coefficients for nonprincipal split primes and for split primes
where the cubic has a root. Only the principal-to-splitting implication remains. -/
namespace BSDLevel92SplitEuler
open BSDDiscriminant23Forms BSDLevel92Theta BSDOddThetaCoefficients BSDLevel92Splitting
open BSDRankZeroIsogenyClass
private abbrev E := short (-1) 1
private instance : (short ((-1:ℤ):ℚ) ((1:ℤ):ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero]
  norm_num [short,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]

private theorem good11 : (BSDShortCubicIntegers.delta (-1) 1:ZMod 11)≠0 := by decide
private theorem good13 : (BSDShortCubicIntegers.delta (-1) 1:ZMod 13)≠0 := by decide

theorem trace (p : ℕ) [Fact p.Prime] (h2 : p≠2) (h23 : p≠23) (sq : IsSquare (-23:ZMod p))
    (covered : Represents U p ∨ HasRoot p) : coefficient p=E.LFunction p := by
  have prime : p.Prime := Fact.out
  by_cases hp : 16<p
  · apply BSDLevel92ParityComparison.exact_of_parity p hp h23
    rw [BSDLevel92CubicReciprocity.theta_parity p prime h2]
    have impl := BSDDiscriminant23PrincipalPrime.principal_of_root p h2 h23 sq
    obtain ⟨v,h⟩ | ⟨nv,h⟩ := theta_value p h2 h23 sq
    · have root : HasRoot p := covered.resolve_left (BSDDiscriminant23Counts.incompatible p v)
      have even : ¬Odd (E.LFunction p) := fun e ↦ (trace_odd_iff p h2 h23).mp e root
      rw [h,show ((2:ℤ):ZMod 2)=0 by decide,eq_comm,ZMod.intCast_zmod_eq_zero_iff_dvd]
      change (2:ℤ)∣E.LFunction p
      rw [Int.odd_iff] at even; omega
    · obtain ⟨k,hk⟩ := (trace_odd_iff p h2 h23).mpr fun rt ↦ nv (impl rt)
      change _=((E.LFunction p:ℤ):ZMod 2)
      rw [h,hk]; push_cast; rw [show (2:ZMod 2)=0 by decide]; simp only [zero_mul,zero_add]; decide
  · by_cases low : p≤8
    · exact prefix_agrees low
    have tab : ∀ i : Fin 17, 8 < i.val → i.val.Prime → i.val=11 ∨ i.val=13 := by decide
    rcases tab ⟨p,by omega⟩ (by dsimp; omega) prime with ep|ep <;> change p=_ at ep
    all_goals subst p
    · exact (show coefficient 11=BSDShortFourierCoefficients.trace (-1) 1 11 by decide +kernel).trans
        (BSDShortFourierCoefficients.good_trace (-1) 1 11 (by decide) good11).symm
    · exact (show coefficient 13=BSDShortFourierCoefficients.trace (-1) 1 13 by decide +kernel).trans
        (BSDShortFourierCoefficients.good_trace (-1) 1 13 (by decide) good13).symm

theorem prime_powers (p : ℕ) [Fact p.Prime] (h2 : p≠2) (h23 : p≠23) (sq : IsSquare (-23:ZMod p))
    (covered : Represents U p ∨ HasRoot p) (k : ℕ) : coefficient (p^k)=E.LFunction (p^k) := by
  have good : (BSDShortCubicIntegers.delta (-1) 1:ZMod p)≠0 := by
    norm_num [BSDShortCubicIntegers.delta]; intro e
    exact h23 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide)).mp ((ZMod.natCast_eq_zero_iff 23 p).mp e))
  have e (j : ℕ) := (BSDShortTwistCoefficients.prime_data (-1) 1 p h2 good).2 j
  simp only [Int.cast_neg,Int.cast_one] at e
  have cp := trace p h2 h23 sq covered
  induction k using Nat.twoStepInduction with
  | zero => simpa using (prefix_agrees (by decide : 1≤8))
  | one => simpa using cp
  | more j ih ih' => rw [BSDLevel92PrimePowers.recurrence p h2 h23,e,cp,ih,ih']

theorem weakBSD (principal_splits : ∀ (p : ℕ) [Fact p.Prime], 16<p → p≠23 → IsSquare (-23:ZMod p) →
    Represents V p → HasRoot p) : WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  apply BSDLevel92Splitting.weakBSD
  intro p _ big away sq
  exact ⟨BSDDiscriminant23PrincipalPrime.principal_of_root p (by omega) away sq,principal_splits p big away sq⟩

end BSDLevel92SplitEuler

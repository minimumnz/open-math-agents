import BSDLevel92ParityComparison
import BSDHeckeTraceRigidity

/-! Exact agreement on all inert prime-power Euler coefficients. At split
primes, elliptic prime-power congruences give an alternative to a parity comparison. -/
namespace BSDLevel92PrimePowers
open BSDOddThetaCoefficients BSDRankZeroIsogenyClass
private abbrev E := short (-1) 1
private instance : (short ((-1:ℤ):ℚ) ((1:ℤ):ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero]
  norm_num [short,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]

theorem recurrence (p : ℕ) [Fact p.Prime] (h2 : p≠2) (h23 : p≠23) (j : ℕ) :
    coefficient (p^(j+2))=coefficient p*coefficient (p^(j+1))-(p:ℤ)*coefficient (p^j) := by
  have e := BSDLevel92Eigenform.eigen p (p^(j+1)) Fact.out h2 h23
  have d : p∣p^(j+1) := dvd_pow_self _ (Nat.succ_ne_zero j)
  have q : p^(j+1)/p=p^j := by rw [pow_succ' p j,Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
  rw [BSDLevel92HeckeTest.transform,if_pos d,q,←pow_succ' p (j+1)] at e
  exact eq_sub_of_add_eq e

theorem inert (p : ℕ) [Fact p.Prime] (h2 : p≠2) (ns : ¬IsSquare (-23:ZMod p)) (k : ℕ) :
    coefficient (p^k)=E.LFunction (p^k) := by
  have ram : IsSquare (-23:ZMod 23) := ⟨0,by decide⟩
  have h23 : p≠23 := by rintro rfl; exact ns ram
  have good : (BSDShortCubicIntegers.delta (-1) 1:ZMod p)≠0 := by
    norm_num [BSDShortCubicIntegers.delta]; intro e
    exact h23 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide)).mp ((ZMod.natCast_eq_zero_iff 23 p).mp e))
  have e (j : ℕ) := (BSDShortTwistCoefficients.prime_data (-1) 1 p h2 good).2 j
  simp only [Int.cast_neg,Int.cast_one] at e
  have cp := BSDLevel92ParityComparison.inert p h2 ns
  induction k using Nat.twoStepInduction with
  | zero => simpa using (prefix_agrees (by decide : 1≤8))
  | one => simpa using cp
  | more j ih ih' => rw [recurrence p h2 h23,e,cp,ih,ih']

theorem exact_of_congruences (p : ℕ) [Fact p.Prime] (h2 : p≠2) (h23 : p≠23)
    (asd : ∀ j : ℕ, (p:ℤ)^(j+2) ∣ coefficient (p^(j+2))-E.LFunction p*coefficient (p^(j+1))+
      (p:ℤ)*coefficient (p^j)) : coefficient p=E.LFunction p :=
  BSDHeckeTraceRigidity.identify (Fact.out : p.Prime).one_lt _ _ (fun j ↦ coefficient (p^j))
    (by rw [pow_zero]; decide +kernel) (by rw [pow_one]) (recurrence p h2 h23) asd

theorem weakBSD (asd : ∀ (p : ℕ), p.Prime → 16<p → p≠23 → IsSquare (-23:ZMod p) →
    ∀ j : ℕ, (p:ℤ)^(j+2) ∣ coefficient (p^(j+2))-E.LFunction p*coefficient (p^(j+1))+
      (p:ℤ)*coefficient (p^j)) : WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  apply BSDLevel92ParityComparison.weakBSD
  intro p prime hp h23 sq
  let : Fact p.Prime := ⟨prime⟩
  rw [exact_of_congruences p (by omega) h23 (asd p prime hp h23 sq)]

end BSDLevel92PrimePowers

import BSDLevel92CuspEigenform
import BSDLevel92PrimeParity

/-! The Hecke growth bound and the two residue comparisons determine the
exact elliptic coefficients at inert good primes. -/
namespace BSDLevel92ParityComparison
open BSDOddThetaCoefficients BSDRankZeroIsogenyClass
noncomputable section
private abbrev E := short (-1) 1
private instance : (short ((-1:ℤ):ℚ) ((1:ℤ):ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff,isUnit_iff_ne_zero]
  norm_num [short,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]

private theorem centered (p : ℕ) [Fact p.Prime] (hp : 16<p) (h23 : p≠23) :
    2*|E.LFunction p|<(p:ℤ) := by
  have good : (BSDShortCubicIntegers.delta (-1) 1:ZMod p)≠0 := by
    norm_num [BSDShortCubicIntegers.delta]; intro e
    exact h23 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide)).mp ((ZMod.natCast_eq_zero_iff 23 p).mp e))
  have h := BSDHasseInvariant.recover (-1) 1 p hp good
  simp only [Int.cast_neg,Int.cast_one] at h
  rw [show E.LFunction p=_ from h]
  let z := ((BSDHasseInvariant.polynomial (-1) 1 p)^(p/2)).coeff (p-1)
  obtain ⟨l,u⟩ := z.valMinAbs_mem_Ioc
  change -(p:ℤ) < z.valMinAbs*2 at l
  change z.valMinAbs*2 ≤ (p:ℤ) at u
  change 2*|z.valMinAbs| < _
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rcases le_total 0 z.valMinAbs with hz|hz
  · rw [abs_of_nonneg hz]; omega
  · rw [abs_of_nonpos hz]; omega

theorem exact_of_parity (p : ℕ) [Fact p.Prime] (hp : 16<p) (h23 : p≠23)
    (parity : (coefficient p:ZMod 2)=(E.LFunction p:ZMod 2)) :
    coefficient p=E.LFunction p := by
  have h2 : p≠2 := by omega
  have bound := BSDLevel92CuspEigenform.bound p h2 h23
  have a := centered p hp h23
  have cp : IsCoprime (2:ℤ) (p:ℤ) :=
    (show Nat.Coprime 2 p from ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Fact.out : p.Prime)).not.mpr h2.symm
      |> Nat.prime_two.coprime_iff_not_dvd.mpr)).isCoprime
  have h := cp.mul_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp parity)
    ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (BSDLevel92DifferentialIdentity.trace_mod p h2 h23))
  obtain ⟨k,eq⟩ := h
  have l := neg_le_abs (coefficient p)
  have u := le_abs_self (coefficient p)
  have l' := neg_le_abs (E.LFunction p)
  have u' := le_abs_self (E.LFunction p)
  have e : k=0 := by
    rcases lt_trichotomy k 0 with hk|rfl|hk
    · have h := mul_le_mul_of_nonneg_left (show k≤ -1 by omega) (show 0≤2*(p:ℤ) by positivity)
      linarith
    · rfl
    · have h := mul_le_mul_of_nonneg_left (show 1≤k by omega) (show 0≤2*(p:ℤ) by positivity)
      linarith
  rw [e,mul_zero] at eq
  omega

private theorem d11 : (BSDShortCubicIntegers.delta (-1) 1:ZMod 11)≠0 := by decide
private theorem d13 : (BSDShortCubicIntegers.delta (-1) 1:ZMod 13)≠0 := by decide
private theorem ramified : IsSquare (-23:ZMod 23) := ⟨0,by decide⟩

private theorem small (p : ℕ) [Fact p.Prime] (hp : p≤16) : coefficient p=E.LFunction p := by
  by_cases low : p≤8
  · exact prefix_agrees low
  have tab : ∀ i : Fin 17, 8 < i.val → i.val.Prime → i.val=11 ∨ i.val=13 := by decide
  rcases tab ⟨p,by omega⟩ (by dsimp; omega) Fact.out with e|e <;> change p=_ at e
  all_goals subst p
  · exact (show coefficient 11=BSDShortFourierCoefficients.trace (-1) 1 11 by decide +kernel).trans
      (BSDShortFourierCoefficients.good_trace (-1) 1 11 (by decide) d11).symm
  · exact (show coefficient 13=BSDShortFourierCoefficients.trace (-1) 1 13 by decide +kernel).trans
      (BSDShortFourierCoefficients.good_trace (-1) 1 13 (by decide) d13).symm

theorem inert (p : ℕ) [Fact p.Prime] (h2 : p≠2) (ns : ¬IsSquare (-23:ZMod p)) :
    coefficient p=E.LFunction p := by
  by_cases low : p≤16
  · exact small p low
  have ne : p≠23 := by rintro rfl; exact ns ramified
  exact exact_of_parity p (by omega) ne (BSDLevel92PrimeParity.inert p h2 ns)

/-- In this criterion only parity at split good primes remains. -/
theorem weakBSD (split : ∀ p : ℕ, p.Prime → 16<p → p≠23 → IsSquare (-23:ZMod p) →
    (coefficient p:ZMod 2)=(E.LFunction p:ZMod 2)) : WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  apply BSDLevel92Eigenform.weakBSD
  intro p prime hp h23
  let : Fact p.Prime := ⟨prime⟩
  have eq : coefficient p=E.LFunction p := by
    by_cases sq : IsSquare (-23:ZMod p)
    · exact exact_of_parity p hp h23 (split p prime hp h23 sq)
    · exact inert p (by omega) sq
  rw [eq]; exact centered p hp h23

end
end BSDLevel92ParityComparison

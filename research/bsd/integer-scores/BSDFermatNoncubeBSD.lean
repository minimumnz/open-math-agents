import BSDFermatNoncubeRanks
import BSDFermatNoncubePrimes
import BSDMordellCompanions

/-! Weak BSD at rank zero on normalized prime-noncube twists of the
Fermat cubic and their rational three-isogenous partners. -/
namespace BSDFermatNoncubeBSD
open WeierstrassCurve WeierstrassCurve.Affine BSDMordellScaling BSDMordellCompanions BSDFermatTwistCoefficients BSDFermatTwistParity

/-- All the hypotheses are finite arithmetic tests on D. -/
theorem family {D : ℤ} (hD : D%4=1) (hs : Squarefree D.natAbs)
    (noncube : ∀ p∈D.natAbs.primeFactorsList, ∀ x : ZMod p, x^3≠2) :
    AtRank (16*(D:ℚ)^3) 0 ∧ AtRank (-432*(D:ℚ)^3) 0 := by
  have ha : Away D.natAbs := by
    intro p hp hd
    have H := noncube p ((Nat.mem_primeFactorsList hs.ne_zero).mpr ⟨hp,hd⟩)
    by_contra! small
    interval_cases p <;> first | exact H 0 (by decide) | exact H 2 (by decide) | norm_num at hp
  have hr := BSDFermatNoncubeRanks.rank_zero (D:=D) (by exact ⟨D/2,by omega⟩) hs noncube
  have eq : E D=curve (16*(D:ℚ)^3) := by simp [E]
  have allOrders : ∀ L, HasseWeil.HasMeromorphicContinuation (curve (16*(D:ℚ)^3)) L →
      meromorphicOrderAt L 1=0 := by
    intro L hL; rw [←eq] at hL
    exact BSDFermatNoncubePrimes.order_zero hD hs ha noncube hL
  obtain ⟨L,_,hL,_⟩ := BSDFermatCentralTest.exists_magnitude hD hs ha
  rw [eq] at hL
  have bsd : NumberField.WeakBSD (curve (16*(D:ℚ)^3)) :=
    ⟨L,hL,by rw [hr]; exact allOrders L hL⟩
  refine ⟨⟨hr,bsd,by simpa using allOrders⟩,?_⟩
  have hd : (D:ℚ)≠0 := by exact_mod_cast (show D≠0 by omega)
  convert partner_atRank (mul_ne_zero (by norm_num : (16:ℚ)≠0) (pow_ne_zero 3 hd)) bsd hr using 1; ring

/-- Every normalized divisor of a certified parameter inherits both rank-zero results. -/
theorem of_divisor {M : ℕ} (hs : Squarefree M)
    (noncube : ∀ p∈M.primeFactorsList, ∀ x : ZMod p, x^3≠2)
    {D : ℤ} (hD : D%4=1) (hd : D.natAbs∣M) :
    AtRank (16*(D:ℚ)^3) 0 ∧ AtRank (-432*(D:ℚ)^3) 0 := by
  apply family hD (hs.squarefree_of_dvd hd)
  intro p hp
  exact noncube p ((Nat.mem_primeFactorsList hs.ne_zero).mpr
    ⟨Nat.prime_of_mem_primeFactorsList hp,(Nat.dvd_of_mem_primeFactorsList hp).trans hd⟩)

/-- A reusable certificate for every signed, normalized divisor of the seven-prime example. -/
theorem seven_divisors {D : ℤ} (hD : D%4=1) (hdiv : D.natAbs∣19086408523) :
    AtRank (16*(D:ℚ)^3) 0 ∧ AtRank (-432*(D:ℚ)^3) 0 := by
  let d : ℕ := 19086408523
  have hd : d≠0 := by decide
  have factors : d.primeFactorsList=[7,13,19,37,61,67,73] := by decide +kernel
  have hs : Squarefree d := (Nat.squarefree_iff_nodup_primeFactorsList hd).mpr (by rw [factors]; decide)
  have mem (p : ℕ) (hp : p∈d.primeFactorsList) : p=7 ∨ p=13 ∨ p=19 ∨ p=37 ∨ p=61 ∨ p=67 ∨ p=73 := by
    simpa [factors] using hp
  apply of_divisor hs _ hD hdiv
  intro p hp
  rcases mem p hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem divisor_count : (19086408523:ℕ).divisors.card=128 := by
  rw [Nat.card_divisors (by decide)]
  decide +kernel

theorem seven_primes : AtRank (16*(-19086408523:ℚ)^3) 0 ∧ AtRank (-432*(-19086408523:ℚ)^3) 0 :=
  seven_divisors (D:=-19086408523) (by decide) (dvd_refl _)

end BSDFermatNoncubeBSD

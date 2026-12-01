import BSDFermatNoncubePrimes
import BSDFermatCubicCoefficients

/-! An elementary infinitude proof for primes where 2 has no cube root.
Factor a primary Eisenstein integer with odd imaginary coordinate. -/
namespace BSDFermatNoncubeInfinitude
open BSDMordellPrior BSDMordellPrior.OMAJ0 BSDFermatSymbolParity

/-- A primary generator of prime norm computes the Frobenius trace. -/
theorem prime_trace {p : ℕ} (hp : p.Prime) {w : leadE_Eis} (hw : w ∈ leadE_Set p) :
    traceAt p = 2 * w.re - w.im := by
  have coeff : traceAt p = leadE_coeff (fun _ ↦ 1) p := by
    change (BSDMordellScaling.curve (16 : ℚ)).LFunction p = _
    rw [BSDFermatCubicCoefficients.coeff, leadE_coeff_eq_latticeCoeff, leadE_latticeCoeff_eq]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : v.1 % 3 = 1 ∧ v.2 % 3 = 0 <;>
      simp [leadE_phiA, leadE_phiB, h, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have twist : leadE_IsTwist id := ⟨rfl, fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have eq : leadE_psi (fun _ ↦ 1) = id := funext fun z ↦ one_mul z
  rw [coeff, leadE_coeff, eq, leadE_sum_prime twist hp hw]
  simp [QuadraticAlgebra.re_star, QuadraticAlgebra.re_add]
  ring

private theorem norm_dvd {p n : ℕ} {z : leadE_Eis} (hz : z ∈ leadE_Set n) (hd : p ∣ n) :
    (p : leadE_Eis) ∣ z * star z := by
  rw [leadE_mul_star, (leadE_mem_set.mp hz).1, Int.cast_natCast]
  obtain ⟨c, rfl⟩ := hd
  exact ⟨(c : leadE_Eis), Nat.cast_mul _ _⟩

private theorem extract_factor (n : ℕ) (z : leadE_Eis) (hz : z ∈ leadE_Set n)
    (ho : Odd z.im) (hs : ∀ p : ℕ, p.Prime → p ∣ n → p % 3 = 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∃ w ∈ leadE_Set p, Odd w.im := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    have hn0 : n ≠ 0 := by
      obtain ⟨hn, hu, hv⟩ := leadE_mem_set.mp hz
      have hm := leadE_mod_norm hu hv
      change leadE_nm z % 3 = 1 at hm
      rw [hn] at hm
      omega
    have hn1 : n ≠ 1 := by
      rintro rfl
      rw [leadE_set_one, Finset.mem_singleton] at hz
      subst z
      simp [QuadraticAlgebra.im_one] at ho
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    have hd : p ∣ n := Nat.minFac_dvd n
    obtain ⟨π, hnorm, hu, hv⟩ := leadE_exists_nm_eq_prime hp (hs p hp hd)
    have hw : π ∈ leadE_Set p := leadE_mem_set.mpr ⟨hnorm, hu, hv⟩
    have hπ : π ∣ (p : leadE_Eis) := by
      refine ⟨star π, ?_⟩
      rw [leadE_mul_star, hnorm, Int.cast_natCast]
    obtain ⟨w, hw, y, hzy⟩ : ∃ w ∈ leadE_Set p, ∃ y, z = w * y := by
      rcases (leadE_prime_of_nm hp hnorm).dvd_or_dvd (hπ.trans (norm_dvd hz hd)) with h | h
      · exact ⟨π, hw, h⟩
      · obtain ⟨q, hq⟩ := h
        exact ⟨star π, leadE_star_mem hw, star q, by simpa [star_mul'] using congrArg star hq⟩
    by_cases hwo : Odd w.im
    · exact ⟨p, hp, hd, w, hw, hwo⟩
    obtain ⟨m, hm⟩ := hd
    have hme : m < n := by
      have := hp.two_le
      have hm0 : m ≠ 0 := by rintro rfl; simp_all
      rw [hm]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hm0)
    have hy : y ∈ leadE_Set m := leadE_mem_of_mul_mem hw (by simpa only [← hzy, ← hm] using hz)
    have hyo : Odd y.im := by
      by_contra he
      obtain ⟨a, ha⟩ := Int.not_odd_iff_even.mp hwo
      obtain ⟨b, hb⟩ := Int.not_odd_iff_even.mp he
      have even : Even z.im := by
        rw [hzy, QuadraticAlgebra.im_mul, ha, hb]
        exact ⟨w.re * b + a * y.re - 2 * a * b, by ring⟩
      exact (Int.not_odd_iff_even.mpr even) ho
    have hmn : m ∣ n := ⟨p, by rw [hm, mul_comm]⟩
    obtain ⟨q, hq, hqm, rest⟩ := ih m hme y hy hyo (fun q hq hqm ↦ hs q hq (hqm.trans hmn))
    exact ⟨q, hq, hqm.trans hmn, rest⟩

private theorem primitive_split {n : ℕ} {z : leadE_Eis} (hz : z ∈ leadE_Set n) (hu : z.re = 1)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p % 3 = 1 := by
  obtain ⟨hn, hr, hi⟩ := leadE_mem_set.mp hz
  have hm := leadE_mod_norm hr hi
  change leadE_nm z % 3 = 1 at hm
  rw [hn] at hm
  have hp3 : p ≠ 3 := by
    rintro rfl
    have h := Nat.mod_eq_zero_of_dvd hd
    omega
  rcases leadE_mod_three hp hp3 with h | h
  · exact h
  have d : (p : leadE_Eis) ∣ z := by
    rcases (leadE_prime_natCast hp h).dvd_or_dvd (norm_dvd hz hd) with d | d
    · exact d
    obtain ⟨q, hq⟩ := d
    exact ⟨star q, by simpa [star_mul'] using congrArg star hq⟩
  rw [← Int.cast_natCast (R := leadE_Eis) p, leadE_intCast_dvd, hu] at d
  exact (leadE_not_dvd_one hp d.1).elim

/-- There are arbitrarily large primes at which 2 is a cubic nonresidue. -/
theorem exists_prime_gt (H : ℕ) :
    ∃ p : ℕ, H < p ∧ p.Prime ∧ p % 3 = 1 ∧ ∀ x : ZMod p, x ^ 3 ≠ 2 := by
  let K := ∏ i ∈ Finset.range (H + 1), (2*i + 1)
  have ko : Odd K := by
    exact Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one (fun i _ ↦ ⟨i, rfl⟩)
  let z : leadE_Eis := ⟨1, 3 * (K : ℤ)⟩
  let n := (leadE_nm z).natAbs
  have hn : leadE_nm z = (n : ℤ) := (Int.natAbs_of_nonneg (leadE_nm_nonneg _)).symm
  have hz : z ∈ leadE_Set n := leadE_mem_set.mpr ⟨hn, rfl, by simp [z]⟩
  have ho : Odd z.im := (by decide : Odd (3 : ℤ)).mul (by exact_mod_cast ko)
  obtain ⟨p, hp, hd, w, hw, hwo⟩ := extract_factor n z hz ho
    (fun _ h d ↦ primitive_split hz rfl h d)
  have hs := primitive_split hz rfl hp hd
  let : Fact p.Prime := ⟨hp⟩
  have h7 := leadE_seven_le p hs
  have hgt : H < p := by
    by_contra! small
    obtain ⟨i, hi⟩ := hp.odd_of_ne_two (by omega)
    have hK : p ∣ K := by
      have hiH : i ∈ Finset.range (H+1) := Finset.mem_range.mpr (by omega)
      exact hi ▸ Finset.dvd_prod_of_mem (fun i : ℕ ↦ 2*i+1) hiH
    have hk : (p : ℤ) ∣ (K : ℤ) := by exact_mod_cast hK
    have hN : (p : ℤ) ∣ leadE_nm z := by rw [hn]; exact_mod_cast hd
    obtain ⟨k, hk⟩ := hk
    obtain ⟨j, hj⟩ := hN
    apply leadE_not_dvd_one hp
    refine ⟨j + 3*k - 9*(p:ℤ)*k^2, ?_⟩
    change 1^2 - 1*(3*(K:ℤ)) + (3*(K:ℤ))^2 = _ at hj
    rw [hk] at hj
    linear_combination hj
  refine ⟨p, hgt, hp, hs, (BSDFermatNoncubePrimes.trace_odd_iff hp (by omega)).mp ?_⟩
  rw [prime_trace hp hw]
  obtain ⟨k, hk⟩ := hwo
  exact ⟨w.re-k-1, by rw [hk]; ring⟩

end BSDFermatNoncubeInfinitude

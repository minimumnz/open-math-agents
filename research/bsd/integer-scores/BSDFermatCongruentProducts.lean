import BSDFermatNoncubeInfinitude
import BSDFermatNoncubeBSD

/-! Rank-zero Fermat twists with arbitrary congruence and prime-avoidance constraints. -/
namespace BSDFermatCongruentProducts
open BSDMordellCompanions

def GoodPrime (p : ℕ) : Prop := p.Prime ∧ ∀ x : ZMod p, x^3 ≠ 2

private theorem residue {m : ℕ} (hm : 0 < m) :
    ∃ r : ZMod m, ∀ H : ℕ, ∃ p : ℕ, H < p ∧ GoodPrime p ∧ (p : ZMod m) = r := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  by_contra! h
  choose cut hc using h
  obtain ⟨p, hp, hprime, _, hnc⟩ := BSDFermatNoncubeInfinitude.exists_prime_gt (Finset.univ.sup cut)
  have hlt : cut (p : ZMod m) < p := lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ _)) hp
  exact hc _ p hlt ⟨hprime, hnc⟩ rfl

private theorem many {m : ℕ} {r : ZMod m}
    (hr : ∀ H : ℕ, ∃ p : ℕ, H < p ∧ GoodPrime p ∧ (p : ZMod m) = r) (H k : ℕ) :
    ∃ s : Finset ℕ, s.card = k ∧ ∀ p ∈ s, H < p ∧ GoodPrime p ∧ (p : ZMod m) = r := by
  induction k with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨s, hc, hs⟩ := ih
    obtain ⟨p, hp, hg, he⟩ := hr (max H (s.sup id))
    have hgt : s.sup id < p := lt_of_le_of_lt (le_max_right ..) hp
    have fresh : p ∉ s := fun hx ↦ (not_le_of_gt hgt) (Finset.le_sup (f := id) hx)
    refine ⟨insert p s, by simp [fresh, hc], ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨lt_of_le_of_lt (le_max_left ..) hp, hg, he⟩
    · exact hs q hq

private theorem squarefree_product (s : Finset ℕ) (pr : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hprime := pr p (Finset.mem_insert_self ..)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ pr q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps, Nat.squarefree_mul_iff]
    refine ⟨hprime.coprime_iff_not_dvd.mpr ?_, hprime.squarefree, ih hs⟩
    intro hd
    obtain ⟨q, hq, h⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
    exact hps (((hs q hq).dvd_iff_eq hprime.ne_one).mp h ▸ hq)

/-- An arbitrarily large squarefree product equal to one modulo m, with any requested
lower bounds on the number and the size of its distinct prime divisors. -/
theorem product {m : ℕ} (hm : 0 < m) (H k : ℕ) :
    ∃ d : ℕ, H < d ∧ d ≡ 1 [MOD m] ∧ Squarefree d ∧ k ≤ d.primeFactors.card ∧
      ∀ p ∈ d.primeFactors, H < p ∧ GoodPrime p := by
  obtain ⟨r, hr⟩ := residue hm
  obtain ⟨q, hq, hg, hqr⟩ := hr m
  have hcop : q.Coprime m := hg.1.coprime_iff_not_dvd.mpr (fun h ↦ hq.not_ge (Nat.le_of_dvd hm h))
  have rt : r^m.totient = 1 := by
    rw [← hqr, ← Nat.cast_pow]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop)
  obtain ⟨s, hc, hs⟩ := many hr H (m.totient*(k+1))
  let d := ∏ p ∈ s, p
  have hp : ∀ p ∈ s, p.Prime := fun p h ↦ (hs p h).2.1.1
  have sf : Squarefree d := squarefree_product s hp
  have factors : d.primeFactors = s := Nat.primeFactors_prod hp
  have hφ : 0 < m.totient := Nat.totient_pos.mpr hm
  have card := Nat.le_mul_of_pos_left (k+1) hφ
  obtain ⟨p, hps⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have pdiv : p ∣ d := Finset.dvd_prod_of_mem id hps
  refine ⟨d, lt_of_lt_of_le (hs p hps).1 (Nat.le_of_dvd sf.ne_zero.bot_lt pdiv), ?_, sf,
    by rw [factors]; omega, fun p h ↦ ⟨(hs p (factors ▸ h)).1, (hs p (factors ▸ h)).2.1⟩⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  change ((∏ p ∈ s, p : ℕ) : ZMod m) = _
  rw [Nat.cast_prod, Finset.prod_congr rfl (fun p h ↦ (hs p h).2.2), Finset.prod_const,
    hc, pow_mul, rt, one_pow, Nat.cast_one]

/-- Weak BSD at rank zero for both models on arbitrarily large squarefree twists d ≡ 1
modulo any prescribed positive modulus. All prime factors can be required to exceed H. -/
theorem rank_zero {m : ℕ} (hm : 0 < m) (H k : ℕ) :
    ∃ d : ℕ, H < d ∧ d ≡ 1 [MOD m] ∧ Squarefree d ∧ k ≤ d.primeFactors.card ∧
      (∀ p ∈ d.primeFactors, H < p ∧ GoodPrime p) ∧
      AtRank (16*(d:ℚ)^3) 0 ∧ AtRank (-432*(d:ℚ)^3) 0 := by
  obtain ⟨d, hd, hmod, sf, hc, hf⟩ := product (m:=4*m) (by positivity) H k
  have h4 := hmod.of_dvd (dvd_mul_right 4 m)
  change d % 4 = 1 at h4
  have h4z : (d:ℤ)%4=1 := by omega
  have ranks := BSDFermatNoncubeBSD.family h4z (by simpa using sf) (by
    intro p hp
    have h : p ∈ d.primeFactorsList := by simpa using hp
    exact (hf p (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactorsList h, Nat.dvd_of_mem_primeFactorsList h, sf.ne_zero⟩)).2.2)
  exact ⟨d, hd, hmod.of_dvd (dvd_mul_left m 4), sf, hc, hf, by simpa using ranks⟩

end BSDFermatCongruentProducts

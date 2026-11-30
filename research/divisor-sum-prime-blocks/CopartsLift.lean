import CopartsSquareBase
import OMAStatements.S_oeis_a401378

namespace CopartsLift
open Finset OMA.S_oeis_a401378 OMA.S_oeis_a401377

-- The two elementary bridge lemmas below are due to @masmt555 (OMA PR #125732).
theorem external_primes {n : ℕ} (hn : n ≠ 0) :
    (CoprimePartOfDivisorSum n).primeFactors =
      (n.divisors.sum id).primeFactors.filter (fun r => ¬r ∣ n) := by
  classical
  let s := n.divisors.sum id
  have hs : 0 < s := by simpa [s, ArithmeticFunction.sigma_one_apply] using ArithmeticFunction.sigma_pos 1 n hn
  let D := s.divisors.filter (·.Coprime n)
  have one : 1 ∈ D := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hs.ne'⟩,Nat.coprime_one_left _⟩
  let u := D.sup id
  have hu : u ∈ D := by simpa [u] using (sup_mem_of_nonempty (f := id) ⟨1,one⟩)
  obtain ⟨hd, hc⟩ := mem_filter.mp hu
  have hu0 : 0 < u := Nat.pos_of_mem_divisors hd
  have huS := (Nat.mem_divisors.mp hd).1
  change u.primeFactors = s.primeFactors.filter _
  ext r
  simp only [Nat.mem_primeFactors,mem_filter]
  constructor
  · rintro ⟨p,dr,_⟩
    exact ⟨⟨p,dr.trans huS,hs.ne'⟩, p.coprime_iff_not_dvd.mp (hc.coprime_dvd_left dr)⟩
  · rintro ⟨⟨pr,dr,_⟩,outside⟩
    have hcop := pr.coprime_iff_not_dvd.mpr outside
    have hL : r.lcm u ∈ D := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.lcm_dvd dr huS,hs.ne'⟩,
      Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul _ _) (Nat.coprime_mul_iff_left.mpr ⟨hcop,hc⟩)⟩
    have lower : r.lcm u ≤ u := Finset.le_sup (f:=id) hL
    have eqn : r.lcm u = u := le_antisymm lower (Nat.le_of_dvd (Nat.lcm_pos pr.pos hu0) (Nat.dvd_lcm_right _ _))
    exact ⟨pr,eqn ▸ Nat.dvd_lcm_left r u,hu0.ne'⟩

theorem geom_dvd_geom {l e : ℕ} (p : ℕ) (hl : l ∣ e) :
    (∑ i∈range l,p^i) ∣ (∑ i∈range e,p^i) := by
  obtain ⟨c,rfl⟩ := hl
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, Finset.sum_range_add]
    apply dvd_add ih
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    exact dvd_mul_left _ _

private theorem sigma_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (e f : ℕ) :
    (p^e*q^f).divisors.sum id = (p^e).divisors.sum id * (q^f).divisors.sum id := by
  change (∑ d ∈ (p^e*q^f).divisors,d) = (∑ d ∈ (p^e).divisors,d) * ∑ d ∈ (q^f).divisors,d
  have hc := ((Nat.coprime_primes hp hq).mpr hne).pow e f
  simpa only [ArithmeticFunction.sigma_one_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k:=1)).map_mul_of_coprime hc

private theorem sigma_square_dvd {p e : ℕ} (hp : p.Prime) (h : 3 ∣ e+1) :
    (p^2).divisors.sum id ∣ (p^e).divisors.sum id := by
  simp only [Nat.sum_divisors_prime_pow hp]
  exact geom_dvd_geom p h

theorem two_prime_lift {p q e f : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
    (adj : ∀ z : ℕ, p<z → z<q → ¬z.Prime) (he : 3 ∣ e+1) (hf : 3 ∣ f+1) :
    2 ≤ (CoprimePartOfDivisorSum (p^e*q^f)).primeFactors.card := by
  classical
  let m := (p*q)^2
  let n := p^e*q^f
  have hn : n≠0 := Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
  have hs : m.divisors.sum id ∣ n.divisors.sum id := by
    dsimp [m,n]
    rw [mul_pow,sigma_pair hp hq hpq.ne,sigma_pair hp hq hpq.ne]
    exact Nat.mul_dvd_mul (sigma_square_dvd hp he) (sigma_square_dvd hq hf)
  have hcard := CopartsSquareBase p q hp hq hpq adj
  rw [external_primes hn]
  refine hcard.trans (Finset.card_le_card ?_)
  intro t ht
  change t ∈ (m.divisors.sum id).primeFactors.filter (fun r => ¬r∣m) at ht
  obtain ⟨ht,htm⟩ := Finset.mem_filter.mp ht
  obtain ⟨pt,dt,_⟩ := Nat.mem_primeFactors.mp ht
  have hsn : 0<n.divisors.sum id := by
    simpa [ArithmeticFunction.sigma_one_apply] using ArithmeticFunction.sigma_pos 1 n hn
  refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pt,dt.trans hs,hsn.ne'⟩,?_⟩
  intro htn
  have hcommon : t ∣ p*q := by
    obtain h|h := pt.dvd_mul.mp htn
    · exact dvd_mul_of_dvd_left (pt.dvd_of_dvd_pow h) _
    · exact dvd_mul_of_dvd_right (pt.dvd_of_dvd_pow h) _
  exact htm (dvd_trans hcommon (dvd_pow_self _ (by decide : 2≠0)))

#print axioms two_prime_lift
end CopartsLift

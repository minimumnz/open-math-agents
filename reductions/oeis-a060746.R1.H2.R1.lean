import OMAReductions.R_oeis_a060746_R1

-- Reduction oeis-a060746.R1.H2.R1 of step oeis-a060746.R1.H2 (the Luschny and Detlefs forms).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- Write `H(n) = A/b` in lowest terms. Then `num(H(n)/k) = A / gcd(A, k)` for `k ≥ 1`, and with
-- `H(n-1) = C/d` (so `gcd(A, C) = 1` and `d ∣ (n-1)!`) the Detlefs quotient has numerator
-- `A / gcd(A, (n-1)!/d)`. Comparing prime by prime, both identities of the step follow from:
-- for every prime `q ∣ n` with `v_q(H(n)) ≥ 1`, `v_q(H(n)) + v_q(n) ≤ v_q((n-1)!)`
-- (when `q ∣ A` one has `v_q(d) ≤ v_q(n)`). This file proves that reduction in full.
-- The prime `2` never divides `A` (`v_2(H(n)) = -log_2 n`, Mathlib). For an odd prime `q` and
-- `n = q m` one has `H(q m) = H(m)/q + S` with `S` the sum of `1/i`, `i ≤ q m`, `q ∤ i`; the
-- reflection `i ↦ q m - i` gives `v_q(S) ≥ 1`, so `v_q(H(m)) ≤ 1` forces `v_q(H(q m)) ≤ 0`.
-- For `q ≥ 5` one gets `v_q(S) ≥ 2` (Fermat plus `q ∣ ∑ i^(q-3)`, a power sum over `ZMod q`),
-- so `v_q(H(m)) = 2` gives `v_q(H(q m)) = 1`, and the bound follows from Legendre (`m ≥ 3`).
-- For `q = 3` the file proves `v_3(H(n)) ≤ 1` for all `n` (Eswarathasan-Levine tree: writing
-- `n = 3k + r`, `v_3(H(k)) ≤ 0` forces `v_3(H(n)) < 0`, and the only `n` with `v_3(H(n)) ≥ 1` are
-- `2, 7, 22`, checked on the children `6, 7, 8, 21, 22, 23, 66, 67, 68` by exact computation).
-- What remains is `v_q(H(m)) ≥ 3` for primes `q ≥ 5`, split by whether `q ∣ m` (H1, H2).

namespace OMA.R_oeis_a060746_R1_H2_R1

/-- Exact cancellation, primes `p ≥ 5`: `p^3` divides the numerator of `H(m)` and
`v_p(H(m)/p) = v_p(S)`, where `H(p m) = H(m)/p + S` and `S` is the sum of `1/i` over `i ≤ p m`
with `p ∤ i`. Then `v_p(H(p m))` can exceed both valuations, and the bound
`v_p(H(p m)) + v_p(p m) ≤ v_p((p m - 1)!)` is open (a Wolstenholme-type coincidence, e.g.
`m = p - 1` for the Wolstenholme primes 16843 and 2124679). No such case occurs for `n < 3000`. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → 5 ≤ p → 3 ≤ padicValRat p (harmonic m) →
    padicValRat p (harmonic m) - 1 =
      padicValRat p (∑ i ∈ (Finset.Icc 1 (p * m)).filter (fun i => ¬ p ∣ i), (i : ℚ)⁻¹) →
    padicValRat p (harmonic (p * m)) + padicValNat p (p * m) ≤
      padicValNat p ((p * m - 1).factorial)

/-- No cancellation, primes `p ≤ m`, `p ≥ 5`, `p^3` dividing the numerator of `H(m)`: here
`v_p(H(p m)) ≤ v_p(H(m)) - 1`, and the bound reduces to a size estimate for `v_p(H(m))` against
Legendre's formula, via `lcm(1, ..., m)` (Chebyshev) plus a finite check; the case `m < p` is
proved in this file. No such case occurs for `n < 3000`. -/
def H2 : Prop :=
  ∀ p m : ℕ, p.Prime → 5 ≤ p → p ≤ m → 3 ≤ padicValRat p (harmonic m) →
    padicValRat p (harmonic m) - 1 ≠
      padicValRat p (∑ i ∈ (Finset.Icc 1 (p * m)).filter (fun i => ¬ p ∣ i), (i : ℚ)⁻¹) →
    padicValRat p (harmonic (p * m)) + padicValNat p (p * m) ≤
      padicValNat p ((p * m - 1).factorial)

theorem gcd_eq_of (A M N : ℕ) (hNM : N ∣ M)
    (h : ∀ q k : ℕ, q.Prime → q ^ k ∣ A → q ^ k ∣ M → q ^ k ∣ N) :
    Nat.gcd A M = Nat.gcd A N := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q k hq hqk
    exact h q k hq (hqk.trans (Nat.gcd_dvd_left _ _)) (hqk.trans (Nat.gcd_dvd_right _ _))
  · exact Nat.gcd_dvd_gcd_of_dvd_right _ hNM

theorem num_div_nat (A b B : ℕ) (hcop : A.Coprime b) (hb : 0 < b) (hB : 0 < B) :
    ((A : ℚ) / ((b : ℚ) * B)).num = ((A / Nat.gcd A B : ℕ) : ℤ) := by
  have hg0 : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_right _ hB
  have hgA : Nat.gcd A B ∣ A := Nat.gcd_dvd_left _ _
  have hgB : Nat.gcd A B ∣ B := Nat.gcd_dvd_right _ _
  have hBg : 0 < B / Nat.gcd A B := Nat.div_pos (Nat.le_of_dvd hB hgB) hg0
  have key : (A : ℚ) / ((b : ℚ) * B) =
      (((A / Nat.gcd A B : ℕ) : ℤ) : ℚ) / (((b * (B / Nat.gcd A B) : ℕ) : ℤ) : ℚ) := by
    have h1 : ((A / Nat.gcd A B : ℕ) : ℚ) = A / (Nat.gcd A B : ℚ) :=
      Nat.cast_div hgA (by positivity)
    have h2 : ((B / Nat.gcd A B : ℕ) : ℚ) = B / (Nat.gcd A B : ℚ) :=
      Nat.cast_div hgB (by positivity)
    rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, h1, h2]
    have : (Nat.gcd A B : ℚ) ≠ 0 := by positivity
    have : (b : ℚ) ≠ 0 := by positivity
    have : (B : ℚ) ≠ 0 := by positivity
    field_simp
  rw [key]
  apply Rat.num_div_eq_of_coprime
  · positivity
  · rw [Int.natAbs_natCast, Int.natAbs_natCast]
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.coprime_div_left hcop hgA
    · exact Nat.coprime_div_gcd_div_gcd hg0

theorem val_of_dvd_num (x : ℚ) (q : ℕ) [Fact q.Prime] (h : q ∣ x.num.natAbs) :
    padicValRat q x = padicValNat q x.num.natAbs := by
  have hd : ¬ q ∣ x.den := by
    intro hd
    have h1 : q ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd h hd
    rw [x.reduced.gcd_eq_one] at h1
    exact (Fact.out : q.Prime).ne_one (Nat.dvd_one.1 h1)
  rw [padicValRat, padicValNat.eq_zero_of_not_dvd hd]
  simp [padicValInt]

theorem val_of_dvd_den (x : ℚ) (q : ℕ) [Fact q.Prime] (h : q ∣ x.den) :
    padicValRat q x = -(padicValNat q x.den : ℤ) := by
  have hd : ¬ q ∣ x.num.natAbs := by
    intro hd
    have h1 : q ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd hd h
    rw [x.reduced.gcd_eq_one] at h1
    exact (Fact.out : q.Prime).ne_one (Nat.dvd_one.1 h1)
  rw [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hd]
  simp

theorem sum_val (p : ℕ) [Fact p.Prime] (c : ℤ) (s : Finset ℕ) (f : ℕ → ℚ) (hs : s.Nonempty)
    (h : ∀ i ∈ s, 0 < f i ∧ c ≤ padicValRat p (f i)) :
    c ≤ padicValRat p (∑ i ∈ s, f i) := by
  revert h
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro h
    simpa using (h a (by simp)).2
  | cons a s ha hs ih =>
    intro h
    rw [Finset.sum_cons]
    have hs' : ∀ i ∈ s, 0 < f i ∧ c ≤ padicValRat p (f i) :=
      fun i hi => h i (Finset.mem_cons_of_mem hi)
    have ha' := h a (Finset.mem_cons_self a s)
    have hpos : 0 < ∑ i ∈ s, f i := Finset.sum_pos (fun i hi => (hs' i hi).1) hs
    have hmin := padicValRat.min_le_padicValRat_add (p := p) (q := f a)
      (r := ∑ i ∈ s, f i) (by linarith [ha'.1])
    exact le_trans (le_min ha'.2 (ih hs')) hmin

theorem harmonic_split (q m : ℕ) (hq : 0 < q) :
    harmonic (q * m) = harmonic m / q +
      ∑ i ∈ (Finset.Icc 1 (q * m)).filter (fun i => ¬ q ∣ i), (i : ℚ)⁻¹ := by
  rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (q * m)) (fun i => q ∣ i)]
  congr 1
  rw [Finset.sum_div]
  symm
  apply Finset.sum_nbij' (fun j => q * j) (fun i => i / q)
  · intro a ha
    simp only [Finset.mem_Icc] at ha ⊢
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, Nat.mul_le_mul_left q ha.2⟩, dvd_mul_right q a⟩
    nlinarith
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    simp only [Finset.mem_Icc]
    obtain ⟨⟨h1, h2⟩, ⟨c, rfl⟩⟩ := ha
    rw [Nat.mul_div_cancel_left c hq]
    constructor
    · rcases Nat.eq_zero_or_pos c with hc | hc
      · subst hc; simp at h1
      · exact hc
    · exact Nat.le_of_mul_le_mul_left h2 hq
  · intro a _
    exact Nat.mul_div_cancel_left a hq
  · intro a ha
    simp only [Finset.mem_filter] at ha
    exact Nat.mul_div_cancel' ha.2
  · intro a _
    push_cast
    rw [mul_inv]
    ring

theorem S_val (q m : ℕ) [Fact q.Prime] (hq3 : 3 ≤ q) (hm : 1 ≤ m) :
    0 < ∑ i ∈ (Finset.Icc 1 (q * m)).filter (fun i => ¬ q ∣ i), (i : ℚ)⁻¹ ∧
    1 ≤ padicValRat q (∑ i ∈ (Finset.Icc 1 (q * m)).filter (fun i => ¬ q ∣ i), (i : ℚ)⁻¹) := by
  have hqp : q.Prime := Fact.out
  set T := (Finset.Icc 1 (q * m)).filter (fun i => ¬ q ∣ i) with hT
  have hqm : q ≤ q * m := Nat.le_mul_of_pos_right q hm
  have memT : ∀ i, i ∈ T ↔ 1 ≤ i ∧ i ≤ q * m ∧ ¬ q ∣ i := by
    intro i
    simp [hT, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  have hlt : ∀ i ∈ T, 1 ≤ i ∧ i < q * m ∧ ¬ q ∣ i := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := (memT i).1 hi
    refine ⟨h1, lt_of_le_of_ne h2 ?_, h3⟩
    rintro rfl
    exact h3 (dvd_mul_right q m)
  have h1T : 1 ∈ T := (memT 1).2 ⟨le_refl 1, by omega, fun h => hqp.ne_one (Nat.dvd_one.1 h)⟩
  have hne : T.Nonempty := ⟨1, h1T⟩
  have hpos : 0 < ∑ i ∈ T, (i : ℚ)⁻¹ := by
    apply Finset.sum_pos _ hne
    intro i hi
    have := (hlt i hi).1
    positivity
  refine ⟨hpos, ?_⟩
  -- reflection
  have hrefl : ∑ i ∈ T, (i : ℚ)⁻¹ = ∑ i ∈ T, ((q * m - i : ℕ) : ℚ)⁻¹ := by
    apply Finset.sum_nbij' (fun i => q * m - i) (fun i => q * m - i)
    · intro a ha
      obtain ⟨h1, h2, h3⟩ := hlt a ha
      refine (memT _).2 ⟨by omega, by omega, ?_⟩
      intro hd
      apply h3
      have := Nat.dvd_sub (dvd_mul_right q m) hd
      rwa [Nat.sub_sub_self h2.le] at this
    · intro a ha
      obtain ⟨h1, h2, h3⟩ := hlt a ha
      refine (memT _).2 ⟨by omega, by omega, ?_⟩
      intro hd
      apply h3
      have := Nat.dvd_sub (dvd_mul_right q m) hd
      rwa [Nat.sub_sub_self h2.le] at this
    · intro a ha
      have := (hlt a ha).2.1
      omega
    · intro a ha
      have := (hlt a ha).2.1
      omega
    · intro a ha
      rw [Nat.sub_sub_self (hlt a ha).2.1.le]
  have h2S : 2 * ∑ i ∈ T, (i : ℚ)⁻¹ =
      ∑ i ∈ T, ((q * m : ℕ) : ℚ) / ((i : ℚ) * ((q * m - i : ℕ) : ℚ)) := by
    rw [two_mul]
    nth_rewrite 2 [hrefl]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨h1, h2, _⟩ := hlt i hi
    have hc : ((q * m - i : ℕ) : ℚ) + i = ((q * m : ℕ) : ℚ) := by
      rw [← Nat.cast_add]
      congr 1
      omega
    have hi0 : (i : ℚ) ≠ 0 := by positivity
    have hc0 : ((q * m - i : ℕ) : ℚ) ≠ 0 := by
      have : 0 < q * m - i := by omega
      positivity
    rw [← hc]
    field_simp
  have hval2 : 1 ≤ padicValRat q (2 * ∑ i ∈ T, (i : ℚ)⁻¹) := by
    rw [h2S]
    apply sum_val q 1 T _ hne
    intro i hi
    obtain ⟨h1, h2, h3⟩ := hlt i hi
    have hc' : 0 < q * m - i := by omega
    have hc3 : ¬ q ∣ q * m - i := by
      intro hd
      apply h3
      have := Nat.dvd_sub (dvd_mul_right q m) hd
      rwa [Nat.sub_sub_self h2.le] at this
    have hqm0 : 0 < q * m := by omega
    refine ⟨by positivity, ?_⟩
    have hi0 : (i : ℚ) ≠ 0 := by positivity
    have hc0 : ((q * m - i : ℕ) : ℚ) ≠ 0 := by positivity
    have hn0 : ((q * m : ℕ) : ℚ) ≠ 0 := by positivity
    rw [padicValRat.div hn0 (mul_ne_zero hi0 hc0), padicValRat.mul hi0 hc0,
      padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd h3, padicValNat.eq_zero_of_not_dvd hc3]
    have := one_le_padicValNat_of_dvd (p := q) (n := q * m) (by omega) (dvd_mul_right q m)
    omega
  have h20 : padicValRat q (2 : ℚ) = 0 := by
    have : padicValRat q ((2 : ℕ) : ℚ) = padicValNat q 2 := padicValRat.of_nat
    rw [Nat.cast_ofNat] at this
    rw [this, padicValNat.eq_zero_of_not_dvd]
    · rfl
    · intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
  rw [padicValRat.mul (by norm_num) hpos.ne', h20, zero_add] at hval2
  exact hval2

theorem low_val (q m : ℕ) [Fact q.Prime] (hq3 : 3 ≤ q) (hm : 1 ≤ m)
    (he : padicValRat q (harmonic m) ≤ 1) : padicValRat q (harmonic (q * m)) ≤ 0 := by
  have hqp : q.Prime := Fact.out
  obtain ⟨hSpos, hSval⟩ := S_val q m hq3 hm
  have hHm : 0 < harmonic m := harmonic_pos (by omega)
  have hq0 : (q : ℚ) ≠ 0 := by
    have := hqp.pos
    positivity
  have hdiv : padicValRat q (harmonic m / q) = padicValRat q (harmonic m) - 1 := by
    rw [padicValRat.div hHm.ne' hq0, padicValRat.self hqp.one_lt]
  rw [harmonic_split q m hqp.pos]
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hqp.pos
  have hA : 0 < harmonic m / q := div_pos hHm hqpos
  rw [padicValRat.add_eq_of_lt (by linarith) hA.ne' hSpos.ne' (by omega), hdiv]
  omega

theorem harmonic_mul_factorial (k : ℕ) : ∃ z : ℤ, harmonic k * (k.factorial : ℚ) = z := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z * (k + 1) + k.factorial, ?_⟩
    rw [harmonic_succ, Nat.factorial_succ]
    push_cast
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    rw [← hz]
    field_simp

theorem den_harmonic_dvd (k : ℕ) : (harmonic k).den ∣ k.factorial := by
  obtain ⟨z, hz⟩ := harmonic_mul_factorial k
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  have hx : harmonic k = Rat.divInt z (k.factorial : ℤ) := by
    rw [Rat.divInt_eq_div, ← hz]
    push_cast
    field_simp
  have := Rat.den_dvd z (k.factorial : ℤ)
  rw [← hx] at this
  exact_mod_cast this

theorem D_add (p : ℕ) [Fact p.Prime] (c : ℤ) (x y : ℚ) (hx : x = 0 ∨ c ≤ padicValRat p x)
    (hy : y = 0 ∨ c ≤ padicValRat p y) : x + y = 0 ∨ c ≤ padicValRat p (x + y) := by
  rcases hx with rfl | hx
  · rw [zero_add]; exact hy
  rcases hy with rfl | hy
  · rw [add_zero]; exact Or.inr hx
  by_cases h : x + y = 0
  · exact Or.inl h
  · exact Or.inr (le_trans (le_min hx hy) (padicValRat.min_le_padicValRat_add h))

theorem D_mul (p : ℕ) [Fact p.Prime] (a b c : ℤ) (hc : c ≤ a + b) (x y : ℚ)
    (hx : x = 0 ∨ a ≤ padicValRat p x) (hy : y = 0 ∨ b ≤ padicValRat p y) :
    x * y = 0 ∨ c ≤ padicValRat p (x * y) := by
  rcases hx with rfl | hx
  · left; simp
  rcases hy with rfl | hy
  · left; simp
  by_cases hx0 : x = 0
  · left; simp [hx0]
  by_cases hy0 : y = 0
  · left; simp [hy0]
  right
  rw [padicValRat.mul hx0 hy0]
  omega

theorem D_neg (p : ℕ) [Fact p.Prime] (c : ℤ) (x : ℚ) (hx : x = 0 ∨ c ≤ padicValRat p x) :
    -x = 0 ∨ c ≤ padicValRat p (-x) := by
  rcases hx with rfl | hx
  · left; simp
  · right; rwa [padicValRat.neg]

theorem D_sum (p : ℕ) [Fact p.Prime] (c : ℤ) (s : Finset ℕ) (f : ℕ → ℚ)
    (h : ∀ i ∈ s, f i = 0 ∨ c ≤ padicValRat p (f i)) :
    ∑ i ∈ s, f i = 0 ∨ c ≤ padicValRat p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (fun x => x = 0 ∨ c ≤ padicValRat p x)
    (fun a b ha hb => D_add p c a b ha hb) (Or.inl rfl) h

theorem D_nat (p : ℕ) [Fact p.Prime] (N : ℕ) (h : p ∣ N) :
    ((N : ℕ) : ℚ) = 0 ∨ 1 ≤ padicValRat p ((N : ℕ) : ℚ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · left; simp
  · right
    rw [padicValRat.of_nat]
    exact_mod_cast one_le_padicValNat_of_dvd hN h

theorem zmod_sum_range (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k < p - 1) (m : ℕ) :
    ∑ i ∈ Finset.range (p * m), ((i : ℕ) : ZMod p) ^ k = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have base : ∑ i ∈ Finset.range p, ((i : ℕ) : ZMod p) ^ k = 0 := by
    rw [← FiniteField.sum_pow_lt_card_sub_one (ZMod p) k (by rw [ZMod.card]; exact hk)]
    apply Finset.sum_nbij' (fun i : ℕ => (i : ZMod p)) (fun a : ZMod p => a.val)
    · intro a _
      exact Finset.mem_univ _
    · intro a _
      exact Finset.mem_range.2 (ZMod.val_lt a)
    · intro a ha
      exact ZMod.val_cast_of_lt (Finset.mem_range.1 ha)
    · intro a _
      exact ZMod.natCast_zmod_val a
    · intro a _
      rfl
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add, ← base]
    apply Finset.sum_congr rfl
    intro x _
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add]

theorem dvd_sum_T (p m : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    p ∣ ∑ i ∈ (Finset.Icc 1 (p * m)).filter (fun i => ¬ p ∣ i), i ^ (p - 3) := by
  rw [← ZMod.natCast_eq_zero_iff]
  have hset : (Finset.Icc 1 (p * m)).filter (fun i => ¬ p ∣ i) =
      (Finset.range (p * m)).filter (fun i => ¬ p ∣ i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨lt_of_le_of_ne h2 ?_, h3⟩
      rintro rfl
      exact h3 (dvd_mul_right p m)
    · rintro ⟨h1, h3⟩
      refine ⟨⟨?_, h1.le⟩, h3⟩
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact absurd (dvd_zero p) h3
      · exact h
  rw [hset]
  push_cast
  have htot := zmod_sum_range p (p - 3) (by omega) m
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p * m)) (fun i => p ∣ i)] at htot
  have hzero : ∑ i ∈ (Finset.range (p * m)).filter (fun i => p ∣ i),
      ((i : ℕ) : ZMod p) ^ (p - 3) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [(ZMod.natCast_eq_zero_iff i p).2 hi.2, zero_pow (by omega)]
  rw [hzero, zero_add] at htot
  exact htot

theorem fermat_dvd (p i : ℕ) [Fact p.Prime] (hi : ¬ p ∣ i) : p ∣ i ^ (p - 1) - 1 := by
  have hi0 : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; exact hi (dvd_zero p))
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hi0)]
  push_cast
  rw [ZMod.pow_card_sub_one_eq_one, sub_self]
  intro h
  exact hi ((ZMod.natCast_eq_zero_iff i p).1 h)

theorem five_pow (v : ℕ) (hv : 1 ≤ v) : v + 3 ≤ 5 ^ v := by
  induction v with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num
    · have := ih h
      rw [pow_succ]
      omega

theorem S_val2 (q m : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) (hm : 1 ≤ m) :
    2 ≤ padicValRat q (∑ i ∈ (Finset.Icc 1 (q * m)).filter (fun i => ¬ q ∣ i), (i : ℚ)⁻¹) := by
  have hqp : q.Prime := Fact.out
  set T := (Finset.Icc 1 (q * m)).filter (fun i => ¬ q ∣ i) with hT
  have hqm : q ≤ q * m := Nat.le_mul_of_pos_right q hm
  have memT : ∀ i, i ∈ T ↔ 1 ≤ i ∧ i ≤ q * m ∧ ¬ q ∣ i := by
    intro i
    simp [hT, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  have hlt : ∀ i ∈ T, 1 ≤ i ∧ i < q * m ∧ ¬ q ∣ i := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := (memT i).1 hi
    refine ⟨h1, lt_of_le_of_ne h2 ?_, h3⟩
    rintro rfl
    exact h3 (dvd_mul_right q m)
  have h1T : 1 ∈ T := (memT 1).2 ⟨le_refl 1, by omega, fun h => hqp.ne_one (Nat.dvd_one.1 h)⟩
  have hne : T.Nonempty := ⟨1, h1T⟩
  have hpos : 0 < ∑ i ∈ T, (i : ℚ)⁻¹ := by
    apply Finset.sum_pos _ hne
    intro i hi
    have := (hlt i hi).1
    positivity
  -- reflection
  have hrefl : ∑ i ∈ T, (i : ℚ)⁻¹ = ∑ i ∈ T, ((q * m - i : ℕ) : ℚ)⁻¹ := by
    apply Finset.sum_nbij' (fun i => q * m - i) (fun i => q * m - i)
    · intro a ha
      obtain ⟨h1, h2, h3⟩ := hlt a ha
      refine (memT _).2 ⟨by omega, by omega, ?_⟩
      intro hd
      apply h3
      have := Nat.dvd_sub (dvd_mul_right q m) hd
      rwa [Nat.sub_sub_self h2.le] at this
    · intro a ha
      obtain ⟨h1, h2, h3⟩ := hlt a ha
      refine (memT _).2 ⟨by omega, by omega, ?_⟩
      intro hd
      apply h3
      have := Nat.dvd_sub (dvd_mul_right q m) hd
      rwa [Nat.sub_sub_self h2.le] at this
    · intro a ha
      have := (hlt a ha).2.1
      omega
    · intro a ha
      have := (hlt a ha).2.1
      omega
    · intro a ha
      rw [Nat.sub_sub_self (hlt a ha).2.1.le]
  have h2S : 2 * ∑ i ∈ T, (i : ℚ)⁻¹ =
      ∑ i ∈ T, ((q * m : ℕ) : ℚ) / ((i : ℚ) * ((q * m - i : ℕ) : ℚ)) := by
    rw [two_mul]
    nth_rewrite 2 [hrefl]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨h1, h2, _⟩ := hlt i hi
    have hc : ((q * m - i : ℕ) : ℚ) + i = ((q * m : ℕ) : ℚ) := by
      rw [← Nat.cast_add]
      congr 1
      omega
    have hi0 : (i : ℚ) ≠ 0 := by positivity
    have hc0 : ((q * m - i : ℕ) : ℚ) ≠ 0 := by
      have : 0 < q * m - i := by omega
      positivity
    rw [← hc]
    field_simp
  have hqm0 : 0 < q * m := by omega
  have hk : q - 1 = (q - 3) + 2 := by omega
  have hNdvd := D_nat q (q * m) (dvd_mul_right q m)
  have hsplit : ∑ i ∈ T, ((q * m : ℕ) : ℚ) / ((i : ℚ) * ((q * m - i : ℕ) : ℚ)) =
      -(((q * m : ℕ) : ℚ) * ((∑ i ∈ T, i ^ (q - 3) : ℕ) : ℚ)) +
      ((q * m : ℕ) : ℚ) * ∑ i ∈ T, ((i ^ (q - 1) - 1 : ℕ) : ℚ) / (i : ℚ) ^ 2 +
      (((q * m : ℕ) : ℚ) * ((q * m : ℕ) : ℚ)) *
        ∑ i ∈ T, ((i : ℚ) ^ 2 * ((q * m - i : ℕ) : ℚ))⁻¹ := by
    rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨h1, h2, _⟩ := hlt i hi
    have hc : ((q * m - i : ℕ) : ℚ) + i = ((q * m : ℕ) : ℚ) := by
      rw [← Nat.cast_add]
      congr 1
      omega
    have hi0 : (i : ℚ) ≠ 0 := by positivity
    have hc0 : ((q * m - i : ℕ) : ℚ) ≠ 0 := by
      have : 0 < q * m - i := by omega
      positivity
    have hf : ((i ^ (q - 1) - 1 : ℕ) : ℚ) = (i : ℚ) ^ (q - 3) * (i : ℚ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ h1), hk]
      push_cast
      ring
    rw [hf, ← hc]
    push_cast
    field_simp
    ring
  have hD : 2 * ∑ i ∈ T, (i : ℚ)⁻¹ = 0 ∨ 2 ≤ padicValRat q (2 * ∑ i ∈ T, (i : ℚ)⁻¹) := by
    rw [h2S, hsplit]
    apply D_add q 2
    apply D_add q 2
    · apply D_neg
      exact D_mul q 1 1 2 (by norm_num) _ _ hNdvd (D_nat q _ (dvd_sum_T q m hq5))
    · apply D_mul q 1 1 2 (by norm_num) _ _ hNdvd
      apply D_sum
      intro i hi
      obtain ⟨h1, h2, h3⟩ := hlt i hi
      have hi0 : (i : ℚ) ≠ 0 := by positivity
      rcases D_nat q _ (fermat_dvd q i h3) with h0 | hv
      · left; rw [h0, zero_div]
      · by_cases hz : ((i ^ (q - 1) - 1 : ℕ) : ℚ) = 0
        · left; rw [hz, zero_div]
        right
        rw [padicValRat.div hz (pow_ne_zero 2 hi0), padicValRat.pow, padicValRat.of_nat,
          padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h3]
        rw [padicValRat.of_nat] at hv
        simp only [Nat.cast_zero, mul_zero, sub_zero]
        exact hv
    · apply D_mul q 2 0 2 (by norm_num) _ _ (D_mul q 1 1 2 (by norm_num) _ _ hNdvd hNdvd)
      apply D_sum
      intro i hi
      obtain ⟨h1, h2, h3⟩ := hlt i hi
      have hc3 : ¬ q ∣ q * m - i := by
        intro hd
        apply h3
        have := Nat.dvd_sub (dvd_mul_right q m) hd
        rwa [Nat.sub_sub_self h2.le] at this
      have hi0 : (i : ℚ) ≠ 0 := by positivity
      have hc0 : ((q * m - i : ℕ) : ℚ) ≠ 0 := by
        have : 0 < q * m - i := by omega
        positivity
      right
      rw [padicValRat.inv, padicValRat.mul (pow_ne_zero 2 hi0) hc0, padicValRat.pow,
        padicValRat.of_nat, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h3,
        padicValNat.eq_zero_of_not_dvd hc3]
      simp
  have h20 : padicValRat q (2 : ℚ) = 0 := by
    have : padicValRat q ((2 : ℕ) : ℚ) = padicValNat q 2 := padicValRat.of_nat
    rw [Nat.cast_ofNat] at this
    rw [this, padicValNat.eq_zero_of_not_dvd]
    · rfl
    · intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
  rcases hD with h0 | hD
  · exfalso
    have : (0 : ℚ) < 2 * ∑ i ∈ T, (i : ℚ)⁻¹ := by positivity
    linarith
  rw [padicValRat.mul (by norm_num) hpos.ne', h20, zero_add] at hD
  exact hD

theorem mid_val (q m : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) (he : padicValRat q (harmonic m) = 2) :
    padicValRat q (harmonic (q * m)) + padicValNat q (q * m) ≤
      padicValNat q ((q * m - 1).factorial) := by
  have hqp : q.Prime := Fact.out
  have hm1 : m ≠ 0 := by
    rintro rfl
    simp at he
  have hm : 1 ≤ m := by omega
  have hm2 : m ≠ 1 := by
    rintro rfl
    norm_num [harmonic_succ] at he
  have hm3 : m ≠ 2 := by
    rintro rfl
    have h2 : harmonic 2 = ((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by norm_num [harmonic_succ]
    rw [h2, padicValRat.div (by norm_num) (by norm_num), padicValRat.of_nat, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd, padicValNat.eq_zero_of_not_dvd] at he
    · simp at he
    · intro h
      have := Nat.le_of_dvd (by norm_num) h
      omega
    · intro h
      have := Nat.le_of_dvd (by norm_num) h
      omega
  obtain ⟨hSpos, _⟩ := S_val q m (by omega) hm
  have hS2 := S_val2 q m hq5 hm
  have hHm : 0 < harmonic m := harmonic_pos hm1
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hqp.pos
  have hdiv : padicValRat q (harmonic m / q) = padicValRat q (harmonic m) - 1 := by
    rw [padicValRat.div hHm.ne' hq0, padicValRat.self hqp.one_lt]
  have hA : 0 < harmonic m / q := div_pos hHm hqpos
  have hv1 : padicValRat q (harmonic (q * m)) = 1 := by
    rw [harmonic_split q m hqp.pos,
      padicValRat.add_eq_of_lt (by linarith) hA.ne' hSpos.ne' (by omega), hdiv, he]
    norm_num
  have hqm0 : q * m ≠ 0 := by positivity
  have hfac : (q * m) * (q * m - 1).factorial = (q * m).factorial :=
    Nat.mul_factorial_pred (by omega)
  have hv := congrArg (padicValNat q) hfac
  rw [padicValNat.mul hqm0 (Nat.factorial_ne_zero _), padicValNat_factorial_mul,
    padicValNat.mul hqp.ne_zero hm1, padicValNat.self hqp.one_lt] at hv
  have hmf : padicValNat q m ≤ padicValNat q m.factorial :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).1
      (pow_padicValNat_dvd.trans (Nat.dvd_factorial (by omega) le_rfl))
  have hvm : padicValNat q m + 3 ≤ m := by
    have hpow : q ^ padicValNat q m ≤ m := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have h5 : 5 ^ padicValNat q m ≤ q ^ padicValNat q m := Nat.pow_le_pow_left hq5 _
    rcases Nat.eq_zero_or_pos (padicValNat q m) with h0 | h0
    · omega
    · have := five_pow _ h0
      omega
  rw [hv1, padicValNat.mul hqp.ne_zero hm1, padicValNat.self hqp.one_lt]
  simp only [Nat.cast_add, Nat.cast_one]
  omega

theorem harmonic_add (a r : ℕ) :
    harmonic (a + r) = harmonic a + ∑ i ∈ Finset.range r, ((a + i + 1 : ℕ) : ℚ)⁻¹ := by
  simp only [harmonic]
  rw [Finset.sum_range_add]

theorem neg_val (q k r : ℕ) [Fact q.Prime] (hq3 : 3 ≤ q) (hk : 1 ≤ k) (hr : r < q)
    (he : padicValRat q (harmonic k) ≤ 0) : padicValRat q (harmonic (q * k + r)) ≤ -1 := by
  have hqp : q.Prime := Fact.out
  obtain ⟨hSpos, hSval⟩ := S_val q k hq3 hk
  have hHk : 0 < harmonic k := harmonic_pos (by omega)
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hqp.pos
  have hdiv : padicValRat q (harmonic k / q) = padicValRat q (harmonic k) - 1 := by
    rw [padicValRat.div hHk.ne' hq0, padicValRat.self hqp.one_lt]
  have hA : 0 < harmonic k / q := div_pos hHk hqpos
  have hRnn : 0 ≤ ∑ i ∈ Finset.range r, ((q * k + i + 1 : ℕ) : ℚ)⁻¹ := by
    apply Finset.sum_nonneg
    intro i _
    positivity
  have hRval : ∑ i ∈ Finset.range r, ((q * k + i + 1 : ℕ) : ℚ)⁻¹ = 0 ∨
      0 ≤ padicValRat q (∑ i ∈ Finset.range r, ((q * k + i + 1 : ℕ) : ℚ)⁻¹) := by
    apply D_sum
    intro i hi
    have hir := Finset.mem_range.1 hi
    have hnd : ¬ q ∣ q * k + i + 1 := by
      intro h
      rw [add_assoc] at h
      have h' := (Nat.dvd_add_right (dvd_mul_right q k)).1 h
      have := Nat.le_of_dvd (by omega) h'
      omega
    right
    rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd]
    simp
  have hSR := D_add q 0 (∑ i ∈ (Finset.Icc 1 (q * k)).filter (fun i => ¬ q ∣ i), (i : ℚ)⁻¹)
    (∑ i ∈ Finset.range r, ((q * k + i + 1 : ℕ) : ℚ)⁻¹) (Or.inr (by omega)) hRval
  have hSRpos : 0 < (∑ i ∈ (Finset.Icc 1 (q * k)).filter (fun i => ¬ q ∣ i), (i : ℚ)⁻¹) +
      ∑ i ∈ Finset.range r, ((q * k + i + 1 : ℕ) : ℚ)⁻¹ := by linarith
  rcases hSR with h0 | hSR
  · linarith
  rw [harmonic_add, harmonic_split q k hqp.pos, add_assoc,
    padicValRat.add_eq_of_lt (by linarith) hA.ne' hSRpos.ne' (by omega), hdiv]
  omega

theorem val3_le (x : ℚ) (A B j : ℕ) (hA : 0 < A) (hB : 0 < B) (hx : x = (A : ℚ) / (B : ℚ))
    (h : ¬ 3 ^ (j + 1) ∣ A) : padicValRat 3 x ≤ j := by
  have hA' : (A : ℚ) ≠ 0 := by positivity
  have hB' : (B : ℚ) ≠ 0 := by positivity
  rw [hx, padicValRat.div hA' hB', padicValRat.of_nat, padicValRat.of_nat]
  have : padicValNat 3 A ≤ j := by
    by_contra hc
    exact h ((padicValNat_dvd_iff_le hA.ne').2 (by omega))
  omega

theorem v3_tree (n : ℕ) : padicValRat 3 (harmonic n) ≤ 0 ∨ n = 2 ∨ n = 7 ∨ n = 22 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
    have hr : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    rcases Nat.eq_zero_or_pos (n / 3) with hk | hk
    · have hn3 : n < 3 := by omega
      interval_cases n
      · left; simp
      · left; norm_num [harmonic_succ]
      · right; left; rfl
    rcases ih (n / 3) (by omega) with he | hk2
    · left
      have := neg_val 3 (n / 3) (n % 3) (le_refl 3) hk hr he
      rw [← hn] at this
      omega
    · have key : ∀ k r : ℕ, (k = 2 ∨ k = 7 ∨ k = 22) → r < 3 →
          padicValRat 3 (harmonic (3 * k + r)) ≤ 0 ∨ 3 * k + r = 2 ∨ 3 * k + r = 7 ∨
            3 * k + r = 22 := by
        intro k r hk hr
        rcases hk with rfl | rfl | rfl <;> interval_cases r
        · left
          exact val3_le _ 49 20 0 (by norm_num) (by norm_num) (by norm_num [harmonic_succ])
            (by norm_num)
        · right; right; left; rfl
        · left
          exact val3_le _ 761 280 0 (by norm_num) (by norm_num) (by norm_num [harmonic_succ])
            (by norm_num)
        · left
          exact val3_le _ 18858053 5173168 0 (by norm_num) (by norm_num)
            (by norm_num [harmonic_succ]) (by norm_num)
        · right; right; right; rfl
        · left
          exact val3_le _ 444316699 118982864 0 (by norm_num) (by norm_num)
            (by norm_num [harmonic_succ]) (by norm_num)
        · left
          exact val3_le _ 209060999005535159677640233 43787662374178602500420800 0
            (by norm_num) (by norm_num) (by norm_num [harmonic_succ]) (by norm_num)
        · left
          exact val3_le _ 14050874595745034300902316411 2933773379069966367528193600 0
            (by norm_num) (by norm_num) (by norm_num [harmonic_succ]) (by norm_num)
        · left
          exact val3_le _ 14094018321907827923954201611 2933773379069966367528193600 0
            (by norm_num) (by norm_num) (by norm_num [harmonic_succ]) (by norm_num)
      have := key (n / 3) (n % 3) hk2 hr
      rw [← hn] at this
      exact this

theorem v3_le_one (n : ℕ) : padicValRat 3 (harmonic n) ≤ 1 := by
  rcases v3_tree n with h | rfl | rfl | rfl
  · omega
  · exact val3_le _ 3 2 1 (by norm_num) (by norm_num) (by norm_num [harmonic_succ]) (by norm_num)
  · exact val3_le _ 363 140 1 (by norm_num) (by norm_num) (by norm_num [harmonic_succ])
      (by norm_num)
  · exact val3_le _ 19093197 5173168 1 (by norm_num) (by norm_num)
      (by norm_num [harmonic_succ]) (by norm_num)

theorem bern (a n : ℕ) : a ^ n * (a + n) ≤ (a + 1) ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_left (a + 1) ih
    calc a ^ (n + 1) * (a + (n + 1)) ≤ (a + 1) * (a ^ n * (a + n)) := by
          rw [pow_succ]
          nlinarith [Nat.zero_le (a ^ n * n)]
      _ ≤ (a + 1) * ((a + 1) ^ n * a) := h
      _ = (a + 1) ^ (n + 1) * a := by ring

theorem fact_two_pow (m : ℕ) : m.factorial * 2 ^ m ≤ (m + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hb := bern (m + 1) (m + 1)
    have h2 : 2 * (m + 1) ^ (m + 1) ≤ (m + 1 + 1) ^ (m + 1) := by
      have : 2 * (m + 1) ^ (m + 1) * (m + 1) ≤ (m + 1 + 1) ^ (m + 1) * (m + 1) := by
        calc 2 * (m + 1) ^ (m + 1) * (m + 1) = (m + 1) ^ (m + 1) * (m + 1 + (m + 1)) := by ring
          _ ≤ _ := hb
      exact Nat.le_of_mul_le_mul_right this (by omega)
    rw [Nat.factorial_succ, pow_succ 2 m]
    calc (m + 1) * m.factorial * (2 ^ m * 2) = 2 * (m + 1) * (m.factorial * 2 ^ m) := by ring
      _ ≤ 2 * (m + 1) * (m + 1) ^ m := Nat.mul_le_mul_left _ ih
      _ = 2 * (m + 1) ^ (m + 1) := by ring
      _ ≤ (m + 1 + 1) ^ (m + 1) := h2

theorem fact_bound (m : ℕ) : m * m.factorial < (m + 1) ^ m := by
  have h1 := fact_two_pow m
  have h2 : m < 2 ^ m := Nat.lt_two_pow_self
  have h3 := Nat.factorial_pos m
  nlinarith

theorem harmonic_le_self (m : ℕ) : harmonic m ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ]
    push_cast
    have : ((m : ℚ) + 1)⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
      linarith
    linarith

theorem small_val (q m : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) (hmq : m < q)
    (he : 3 ≤ padicValRat q (harmonic m))
    (hc : padicValRat q (harmonic m) - 1 ≠
      padicValRat q (∑ i ∈ (Finset.Icc 1 (q * m)).filter (fun i => ¬ q ∣ i), (i : ℚ)⁻¹)) :
    padicValRat q (harmonic (q * m)) + padicValNat q (q * m) ≤
      padicValNat q ((q * m - 1).factorial) := by
  have hqp : q.Prime := Fact.out
  have hm1 : m ≠ 0 := by
    rintro rfl
    simp at he
  have hm : 1 ≤ m := by omega
  have hHm : 0 < harmonic m := harmonic_pos hm1
  -- size bound on the numerator
  have hA0 : 0 < (harmonic m).num.natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hHm.ne'))
  have hAnn : (((harmonic m).num.natAbs : ℕ) : ℤ) = (harmonic m).num :=
    Int.natAbs_of_nonneg (Rat.num_nonneg.2 hHm.le)
  have hAeq : (((harmonic m).num.natAbs : ℕ) : ℚ) = harmonic m * ((harmonic m).den : ℚ) := by
    rw [Rat.mul_den_eq_num, ← hAnn]
    rfl
  have hd : (harmonic m).den ≤ m.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos m) (den_harmonic_dvd m)
  have hAle : (harmonic m).num.natAbs ≤ m * m.factorial := by
    have h1 : harmonic m * ((harmonic m).den : ℚ) ≤ (m : ℚ) * (m.factorial : ℚ) :=
      mul_le_mul (harmonic_le_self m) (by exact_mod_cast hd) (by positivity) (by positivity)
    rw [← hAeq] at h1
    exact_mod_cast h1
  have hlt := fact_bound m
  have hpow : (m + 1) ^ m ≤ q ^ m := Nat.pow_le_pow_left (by omega) m
  have hvA : padicValRat q (harmonic m) ≤ padicValNat q (harmonic m).num.natAbs := by
    simp only [padicValRat, padicValInt]
    omega
  have hqA : q ^ padicValNat q (harmonic m).num.natAbs ≤ (harmonic m).num.natAbs :=
    Nat.le_of_dvd hA0 pow_padicValNat_dvd
  have hvm : padicValNat q (harmonic m).num.natAbs < m := by
    by_contra hcon
    have : q ^ m ≤ q ^ padicValNat q (harmonic m).num.natAbs :=
      Nat.pow_le_pow_right hqp.pos (by omega)
    omega
  -- valuation of H(q m)
  obtain ⟨hSpos, _⟩ := S_val q m (by omega) hm
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hqp.pos
  have hdiv : padicValRat q (harmonic m / q) = padicValRat q (harmonic m) - 1 := by
    rw [padicValRat.div hHm.ne' hq0, padicValRat.self hqp.one_lt]
  have hA : 0 < harmonic m / q := div_pos hHm hqpos
  have hvle : padicValRat q (harmonic (q * m)) ≤ padicValRat q (harmonic m) - 1 := by
    rw [harmonic_split q m hqp.pos,
      padicValRat.add_eq_min (by linarith) hA.ne' hSpos.ne' (by rw [hdiv]; exact hc), hdiv]
    exact min_le_left _ _
  -- factorial valuations
  have hqm : ¬ q ∣ m := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hqmf : ¬ q ∣ m.factorial := fun h => absurd ((hqp.dvd_factorial).1 h) (by omega)
  have hqm0 : q * m ≠ 0 := by positivity
  have hfac : (q * m) * (q * m - 1).factorial = (q * m).factorial :=
    Nat.mul_factorial_pred (by omega)
  have hv := congrArg (padicValNat q) hfac
  rw [padicValNat.mul hqm0 (Nat.factorial_ne_zero _), padicValNat_factorial_mul,
    padicValNat.mul hqp.ne_zero hm1, padicValNat.self hqp.one_lt,
    padicValNat.eq_zero_of_not_dvd hqm, padicValNat.eq_zero_of_not_dvd hqmf] at hv
  rw [padicValNat.mul hqp.ne_zero hm1, padicValNat.self hqp.one_lt,
    padicValNat.eq_zero_of_not_dvd hqm]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a060746_R1.H2 := by
  intro h1 h2
  have K : ∀ n, 1 ≤ n → ∀ q, q.Prime → q ∣ n → 1 ≤ padicValRat q (harmonic n) →
      padicValRat q (harmonic n) + padicValNat q n ≤ padicValNat q ((n - 1).factorial) := by
    intro n hn q hq hqn hv
    have := Fact.mk hq
    obtain ⟨m, rfl⟩ := hqn
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at hn
      · exact h
    by_cases h2q : q = 2
    · subst h2q
      rw [padicValRat_two_harmonic] at hv
      omega
    have hq3 : 3 ≤ q := by
      have := hq.two_le
      omega
    by_cases he : 2 ≤ padicValRat q (harmonic m)
    · by_cases h3 : q = 3
      · subst h3
        have := v3_le_one m
        omega
      · have h4 : q ≠ 4 := by
          rintro rfl
          norm_num at hq
        by_cases he3 : 3 ≤ padicValRat q (harmonic m)
        · by_cases hcan : padicValRat q (harmonic m) - 1 =
              padicValRat q (∑ i ∈ (Finset.Icc 1 (q * m)).filter (fun i => ¬ q ∣ i), (i : ℚ)⁻¹)
          · exact h1 q m hq (by omega) he3 hcan
          · by_cases hqm : q ≤ m
            · exact h2 q m hq (by omega) hqm he3 hcan
            · exact small_val q m (by omega) (by omega) he3 hcan
        · exact mid_val q m (by omega) (by omega)
    · have := low_val q m hq3 hm (by omega)
      omega
  intro n hn
  have hx : 0 < harmonic n := harmonic_pos (by omega)
  have hA0 : (harmonic n).num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hx.ne')
  have hAnn : (((harmonic n).num.natAbs : ℕ) : ℤ) = (harmonic n).num :=
    Int.natAbs_of_nonneg (Rat.num_nonneg.2 hx.le)
  have hxA : harmonic n = (((harmonic n).num.natAbs : ℕ) : ℚ) / ((harmonic n).den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den (harmonic n)]
    rw [← hAnn]
    rfl
  have hcop : (harmonic n).num.natAbs.Coprime (harmonic n).den := (harmonic n).reduced
  have hnum : ∀ B : ℕ, 0 < B → (harmonic n / (B : ℚ)).num =
      (((harmonic n).num.natAbs / Nat.gcd (harmonic n).num.natAbs B : ℕ) : ℤ) := by
    intro B hB
    have := num_div_nat _ _ B hcop (harmonic n).den_pos hB
    rw [← div_div, ← hxA] at this
    exact this
  have hv : ∀ q, q.Prime → q ∣ (harmonic n).num.natAbs →
      padicValRat q (harmonic n) = padicValNat q (harmonic n).num.natAbs := by
    intro q hq h
    have := Fact.mk hq
    exact val_of_dvd_num _ q h
  have hfac : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
  have hn0 : n ≠ 0 := by omega
  have hf0 : (n - 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  constructor
  · rw [hnum _ (Nat.factorial_pos _), hnum _ (Nat.factorial_pos _)]
    congr 2
    apply gcd_eq_of
    · exact Nat.factorial_dvd_factorial (by omega)
    · intro q k hq hA hM
      have := Fact.mk hq
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp
      have hqA : q ∣ (harmonic n).num.natAbs := (dvd_pow_self q hk.ne').trans hA
      have hkA := (padicValNat_dvd_iff_le hA0).1 hA
      rw [← hfac] at hM
      have hkM := (padicValNat_dvd_iff_le (mul_ne_zero hn0 hf0)).1 hM
      rw [padicValNat.mul hn0 hf0] at hkM
      apply (padicValNat_dvd_iff_le hf0).2
      by_cases hqn : q ∣ n
      · have hK := K n hn q hq hqn
        rw [hv q hq hqA] at hK
        have hp1 : 1 ≤ padicValNat q (harmonic n).num.natAbs := by omega
        have := hK (by exact_mod_cast hp1)
        omega
      · rw [padicValNat.eq_zero_of_not_dvd hqn] at hkM
        omega
  · intro hn2
    have hy : 0 < harmonic (n - 1) := harmonic_pos (by omega)
    have hC0 : (harmonic (n - 1)).num.natAbs ≠ 0 :=
      Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hy.ne')
    have hCnn : (((harmonic (n - 1)).num.natAbs : ℕ) : ℤ) = (harmonic (n - 1)).num :=
      Int.natAbs_of_nonneg (Rat.num_nonneg.2 hy.le)
    have hyC : harmonic (n - 1) =
        (((harmonic (n - 1)).num.natAbs : ℕ) : ℚ) / ((harmonic (n - 1)).den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den (harmonic (n - 1))]
      rw [← hCnn]
      rfl
    have hxy : harmonic n = harmonic (n - 1) + (n : ℚ)⁻¹ := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [harmonic_succ]
      simp
    have hd : (harmonic (n - 1)).den ∣ (n - 1).factorial := den_harmonic_dvd _
    obtain ⟨E, hE⟩ := hd
    have hd0 : (harmonic (n - 1)).den ≠ 0 := (harmonic (n - 1)).den_nz
    have hE0 : E ≠ 0 := by
      rintro rfl
      simp at hE
      exact hf0 hE
    -- valuation of 1/n
    have hvinv : ∀ q, q.Prime → padicValRat q (-(n : ℚ)⁻¹) = -(padicValNat q n : ℤ) := by
      intro q hq
      have := Fact.mk hq
      rw [padicValRat.neg, padicValRat.inv, padicValRat.of_nat]
    -- coprimality of the two numerators
    have hcopCA : (harmonic (n - 1)).num.natAbs.Coprime (harmonic n).num.natAbs := by
      apply Nat.coprime_of_dvd
      intro q hq hqC hqA
      have := Fact.mk hq
      have h1 := val_of_dvd_num (harmonic n) q hqA
      have h2 := val_of_dvd_num (harmonic (n - 1)) q hqC
      have p1 := one_le_padicValNat_of_dvd hA0 hqA
      have p2 := one_le_padicValNat_of_dvd hC0 hqC
      have hsum : harmonic n + -harmonic (n - 1) = (n : ℚ)⁻¹ := by rw [hxy]; ring
      have hne : harmonic n + -harmonic (n - 1) ≠ 0 := by
        rw [hsum]
        have : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
        positivity
      have hmin := padicValRat.min_le_padicValRat_add (p := q) hne
      rw [hsum, padicValRat.neg, padicValRat.inv, padicValRat.of_nat, h1, h2] at hmin
      omega
    -- den valuation bound
    have hdval : ∀ q, q.Prime → q ∣ (harmonic n).num.natAbs →
        padicValNat q (harmonic (n - 1)).den ≤ padicValNat q n := by
      intro q hq hqA
      have := Fact.mk hq
      by_cases hqd : q ∣ (harmonic (n - 1)).den
      · have h1 := val_of_dvd_num (harmonic n) q hqA
        have h2 := val_of_dvd_den (harmonic (n - 1)) q hqd
        have p1 := one_le_padicValNat_of_dvd hA0 hqA
        have hsum : harmonic n + -(n : ℚ)⁻¹ = harmonic (n - 1) := by rw [hxy]; ring
        have hne : harmonic n + -(n : ℚ)⁻¹ ≠ 0 := by rw [hsum]; exact hy.ne'
        have hmin := padicValRat.min_le_padicValRat_add (p := q) hne
        rw [hsum, hvinv q hq, h1, h2] at hmin
        omega
      · rw [padicValNat.eq_zero_of_not_dvd hqd]
        omega
    rw [hnum _ (Nat.factorial_pos _)]
    have hgen : ∀ X Y : ℚ, X = (((harmonic n).num.natAbs : ℕ) : ℚ) / ((harmonic n).den : ℚ) →
        Y = (((harmonic (n - 1)).num.natAbs : ℕ) : ℚ) / ((harmonic (n - 1)).den : ℚ) →
        X / ((((harmonic (n - 1)).den * E : ℕ) : ℚ) * Y) =
          (((harmonic n).num.natAbs : ℕ) : ℚ) /
            (((harmonic n).den : ℚ) * ((((harmonic (n - 1)).num.natAbs * E : ℕ)) : ℚ)) := by
      intro X Y hX hY
      rw [hX, hY]
      have : ((harmonic (n - 1)).num.natAbs : ℚ) ≠ 0 := by exact_mod_cast hC0
      have : ((harmonic (n - 1)).den : ℚ) ≠ 0 := by exact_mod_cast hd0
      have : ((harmonic n).den : ℚ) ≠ 0 := by exact_mod_cast (harmonic n).den_nz
      have : (E : ℚ) ≠ 0 := by exact_mod_cast hE0
      push_cast
      field_simp
    have hexpr : harmonic n / (((n - 1).factorial : ℚ) * harmonic (n - 1)) =
        (((harmonic n).num.natAbs : ℕ) : ℚ) /
          (((harmonic n).den : ℚ) * ((((harmonic (n - 1)).num.natAbs * E : ℕ)) : ℚ)) := by
      rw [hE]
      exact hgen _ _ hxA hyC
    rw [hexpr, num_div_nat _ _ _ hcop (harmonic n).den_pos
      (Nat.pos_of_ne_zero (mul_ne_zero hC0 hE0)),
      Nat.Coprime.gcd_mul_left_cancel_right E hcopCA]
    congr 2
    apply gcd_eq_of
    · rw [← hfac, hE]
      exact Dvd.intro_left (n * (harmonic (n - 1)).den) (by ring)
    · intro q k hq hA hM
      have := Fact.mk hq
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp
      have hqA : q ∣ (harmonic n).num.natAbs := (dvd_pow_self q hk.ne').trans hA
      have hkA := (padicValNat_dvd_iff_le hA0).1 hA
      rw [← hfac, hE] at hM
      have hkM := (padicValNat_dvd_iff_le (mul_ne_zero hn0 (mul_ne_zero hd0 hE0))).1 hM
      rw [padicValNat.mul hn0 (mul_ne_zero hd0 hE0), padicValNat.mul hd0 hE0] at hkM
      have hdv := hdval q hq hqA
      apply (padicValNat_dvd_iff_le hE0).2
      by_cases hqn : q ∣ n
      · have hK := K n hn q hq hqn
        rw [hv q hq hqA, hE, padicValNat.mul hd0 hE0] at hK
        have hp1 : 1 ≤ padicValNat q (harmonic n).num.natAbs := by omega
        have := hK (by exact_mod_cast hp1)
        omega
      · rw [padicValNat.eq_zero_of_not_dvd hqn] at hkM hdv
        omega

end OMA.R_oeis_a060746_R1_H2_R1

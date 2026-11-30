import OMAReductions.R_SatoTateConjecture_satoTate_conjecture_R1_H1_R1
import Mathlib

/-!
# Hasse's Theorem for Elliptic Curves over Finite Fields (Manin 1956)

Proves `OMA.R_SatoTateConjecture_satoTate_conjecture_R1_H1_R1.H1`: for every elliptic curve `E`
over `ℚ`, eventually for all primes `p`, `|normalisedAp E p| ≤ 1`, i.e. `|a_p(E)| ≤ 2 √p`.

We follow Manin's (1956) elementary proof using the group law on `E(L)` where
`L = K(√(t³ + A t + B))` over `K = 𝔽_p(t)`:
1. Define the rational-function degree `rdeg(a/b) = max(deg a, deg b)` and prove the Gauss
   degree-sum bound `rdeg(r₁) + rdeg(r₂) ≤ max(deg D, deg M, deg N)` whenever
   `r₁ + r₂ = M/D` and `r₁ r₂ = N/D`.
2. For `R_n = Q + n • P` with `P = (t, η)` and `Q = (t^p, η^p)`, the involution `η ↦ -η`
   negates `R_n`, forcing `x(R_n) ∈ K`; let `d(n) = rdeg(x(R_n))` (and `0` if `R_n = 0`).
3. The elliptic addition-subtraction identities yield Manin's inequality
   `d(n + 1) + d(n - 1) ≤ 2 d(n) + 2` for all `n : ℤ`.
4. Root cancellation of `x(Q + P)` at each `α ∈ 𝔽_p` gives `d(1) = 2 p + 1 - N`, where
   `N = #{(x, y) ∈ 𝔽_p² | y² = x³ + A x + B}`.
5. Together with `d(0) = p`, Manin's inequality implies `0 ≤ n² + (p - N) n + p` for all `n : ℤ`,
   whence `(p - N)² ≤ 4 p` for all primes `p > 3`.
6. For any elliptic curve `E / ℚ` and sufficiently large prime `p`, completing the square and
   cube gives a bijection from `setOfPointsModN E p` to a nonsingular short Weierstrass curve
   over `ZMod p`, yielding `|normalisedAp E p| ≤ 1`.
-/

namespace HasseManin

open Polynomial Real Filter Finset
open scoped Classical BigOperators

/-! ## Section 1: Rational Function Degree and Gauss Degree-Sum Lemma -/

section RatFuncDeg

variable {F : Type*} [Field F]

/-- Degree of a rational function `r = num / denom` in lowest terms. -/
noncomputable def rdeg (r : RatFunc F) : ℕ :=
  max r.num.natDegree r.denom.natDegree

private lemma algebraMap_ratFunc_injective :
    Function.Injective (algebraMap F[X] (RatFunc F)) :=
  IsFractionRing.injective F[X] (RatFunc F)

private lemma algebraMap_ratFunc_eq_zero_iff (a : F[X]) :
    algebraMap F[X] (RatFunc F) a = 0 ↔ a = 0 :=
  map_eq_zero_iff (algebraMap F[X] (RatFunc F)) algebraMap_ratFunc_injective

private lemma div_eq_div_iff_mul_eq_mul {a b c d : F[X]} (hb : b ≠ 0) (hd : d ≠ 0) :
    algebraMap F[X] (RatFunc F) a / algebraMap F[X] (RatFunc F) b =
    algebraMap F[X] (RatFunc F) c / algebraMap F[X] (RatFunc F) d ↔ a * d = c * b := by
  have hb' : algebraMap F[X] (RatFunc F) b ≠ 0 :=
    mt (algebraMap_ratFunc_eq_zero_iff b).mp hb
  have hd' : algebraMap F[X] (RatFunc F) d ≠ 0 :=
    mt (algebraMap_ratFunc_eq_zero_iff d).mp hd
  rw [div_eq_div_iff hb' hd', ← map_mul, ← map_mul]
  exact algebraMap_ratFunc_injective.eq_iff

private lemma natDegree_le_of_dvd_ne_zero {a b : F[X]} (hb : b ≠ 0) (hdvd : a ∣ b) :
    a.natDegree ≤ b.natDegree :=
  Polynomial.natDegree_le_of_dvd hdvd hb

private lemma rdeg_div_le (a b : F[X]) (hb : b ≠ 0) :
    rdeg (algebraMap F[X] (RatFunc F) a / algebraMap F[X] (RatFunc F) b) ≤
      max a.natDegree b.natDegree := by
  set r := algebraMap F[X] (RatFunc F) a / algebraMap F[X] (RatFunc F) b
  have hrel : r.num * b = a * r.denom := by
    have h := (div_eq_div_iff_mul_eq_mul (RatFunc.denom_ne_zero r) hb).mp
      (RatFunc.num_div_denom r)
    exact h
  have hcop : IsCoprime r.num r.denom := RatFunc.isCoprime_num_denom r
  have hden_dvd : r.denom ∣ b :=
    hcop.symm.dvd_of_dvd_mul_left ⟨a, by rw [hrel, mul_comm]⟩
  have hden_le : r.denom.natDegree ≤ b.natDegree := natDegree_le_of_dvd_ne_zero hb hden_dvd
  have hnum_le : r.num.natDegree ≤ a.natDegree := by
    by_cases ha : a = 0
    · have hr0 : r = 0 := by simp [r, ha]
      simp [hr0]
    · have hnum_dvd : r.num ∣ a :=
        hcop.dvd_of_dvd_mul_right ⟨b, by rw [hrel, mul_comm]⟩
      exact natDegree_le_of_dvd_ne_zero ha hnum_dvd
  exact max_le_max hnum_le hden_le

private lemma rdeg_div_of_isCoprime (a b : F[X]) (hb : b ≠ 0) (hcop : IsCoprime a b) :
    rdeg (algebraMap F[X] (RatFunc F) a / algebraMap F[X] (RatFunc F) b) =
      max a.natDegree b.natDegree := by
  apply le_antisymm (rdeg_div_le a b hb)
  set r := algebraMap F[X] (RatFunc F) a / algebraMap F[X] (RatFunc F) b
  have hrel : r.num * b = a * r.denom :=
    (div_eq_div_iff_mul_eq_mul (RatFunc.denom_ne_zero r) hb).mp (RatFunc.num_div_denom r)
  have hb_dvd : b ∣ r.denom :=
    hcop.symm.dvd_of_dvd_mul_left ⟨r.num, by rw [← hrel, mul_comm]⟩
  have hb_le : b.natDegree ≤ r.denom.natDegree :=
    natDegree_le_of_dvd_ne_zero (RatFunc.denom_ne_zero r) hb_dvd
  have ha_le : a.natDegree ≤ r.num.natDegree := by
    by_cases ha : a = 0
    · simp [ha]
    · have hnum0 : r.num ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hrel
        rcases mul_eq_zero.mp hrel.symm with h | h
        · exact ha h
        · exact RatFunc.denom_ne_zero r h
      have ha_dvd : a ∣ r.num :=
        hcop.dvd_of_dvd_mul_right ⟨r.denom, hrel⟩
      exact natDegree_le_of_dvd_ne_zero hnum0 ha_dvd
  exact max_le_max ha_le hb_le

private lemma rdeg_algebraMap (a : F[X]) :
    rdeg (algebraMap F[X] (RatFunc F) a) = a.natDegree := by
  have h1 : algebraMap F[X] (RatFunc F) a =
      algebraMap F[X] (RatFunc F) a / algebraMap F[X] (RatFunc F) 1 := by simp
  rw [h1, rdeg_div_of_isCoprime a 1 one_ne_zero isCoprime_one_right]
  simp

private lemma isCoprime_of_quad_coeffs {a₁ b₁ a₂ b₂ : F[X]}
    (h1 : IsCoprime a₁ b₁) (h2 : IsCoprime a₂ b₂)
    {q : F[X]} (hq : Prime q)
    (hB : q ∣ b₁ * b₂) (hM : q ∣ a₁ * b₂ + a₂ * b₁) (hN : q ∣ a₁ * a₂) : False := by
  have aux : ∀ {x₁ y₁ x₂ y₂ : F[X]}, IsCoprime x₁ y₁ → IsCoprime x₂ y₂ →
      q ∣ y₁ → q ∣ x₁ * y₂ + x₂ * y₁ → q ∣ x₁ * x₂ → False := by
    intro x₁ y₁ x₂ y₂ hc1 hc2 hy1 hsum hprod
    have hx1 : ¬ q ∣ x₁ := fun h => hq.not_unit (hc1.isUnit_of_dvd' h hy1)
    have hx2 : q ∣ x₂ := (hq.dvd_or_dvd hprod).resolve_left hx1
    have hxy2 : q ∣ x₁ * y₂ := by
      have : x₁ * y₂ = (x₁ * y₂ + x₂ * y₁) - x₂ * y₁ := by ring
      rw [this]
      exact dvd_sub hsum (dvd_mul_of_dvd_right hy1 x₂)
    have hy2 : q ∣ y₂ := (hq.dvd_or_dvd hxy2).resolve_left hx1
    exact hq.not_unit (hc2.isUnit_of_dvd' hx2 hy2)
  rcases hq.dvd_or_dvd hB with hb1 | hb2
  · exact aux h1 h2 hb1 hM hN
  · exact aux h2 h1 hb2 (by rwa [add_comm]) (by rwa [mul_comm])

/-- Gauss degree-sum lemma: if `r₁ + r₂ = M / D` and `r₁ * r₂ = N / D` with `D ≠ 0`, then
`rdeg r₁ + rdeg r₂ ≤ max (deg D) (max (deg M) (deg N))`. -/
private lemma rdeg_add_rdeg_le_of_sum_prod (r₁ r₂ : RatFunc F) (M N D : F[X]) (hD : D ≠ 0)
    (hsum : r₁ + r₂ = algebraMap F[X] (RatFunc F) M / algebraMap F[X] (RatFunc F) D)
    (hprod : r₁ * r₂ = algebraMap F[X] (RatFunc F) N / algebraMap F[X] (RatFunc F) D) :
    rdeg r₁ + rdeg r₂ ≤ max D.natDegree (max M.natDegree N.natDegree) := by
  set a₁ := r₁.num
  set b₁ := r₁.denom
  set a₂ := r₂.num
  set b₂ := r₂.denom
  have hb₁ : b₁ ≠ 0 := RatFunc.denom_ne_zero r₁
  have hb₂ : b₂ ≠ 0 := RatFunc.denom_ne_zero r₂
  have hb₁₂ : b₁ * b₂ ≠ 0 := mul_ne_zero hb₁ hb₂
  have hc₁ : IsCoprime a₁ b₁ := RatFunc.isCoprime_num_denom r₁
  have hc₂ : IsCoprime a₂ b₂ := RatFunc.isCoprime_num_denom r₂
  have hb₁' : algebraMap F[X] (RatFunc F) b₁ ≠ 0 :=
    mt (algebraMap_ratFunc_eq_zero_iff b₁).mp hb₁
  have hb₂' : algebraMap F[X] (RatFunc F) b₂ ≠ 0 :=
    mt (algebraMap_ratFunc_eq_zero_iff b₂).mp hb₂
  have hsum_eq : algebraMap F[X] (RatFunc F) (a₁ * b₂ + a₂ * b₁) /
      algebraMap F[X] (RatFunc F) (b₁ * b₂) =
      algebraMap F[X] (RatFunc F) M / algebraMap F[X] (RatFunc F) D := by
    rw [← hsum, ← RatFunc.num_div_denom r₁, ← RatFunc.num_div_denom r₂]
    simp only [map_add, map_mul]
    rw [div_add_div _ _ hb₁' hb₂']
    ring
  have hprod_eq : algebraMap F[X] (RatFunc F) (a₁ * a₂) /
      algebraMap F[X] (RatFunc F) (b₁ * b₂) =
      algebraMap F[X] (RatFunc F) N / algebraMap F[X] (RatFunc F) D := by
    rw [← hprod, ← RatFunc.num_div_denom r₁, ← RatFunc.num_div_denom r₂]
    simp only [map_mul]
    rw [div_mul_div_comm]
  have hrelM : (a₁ * b₂ + a₂ * b₁) * D = M * (b₁ * b₂) :=
    (div_eq_div_iff_mul_eq_mul hb₁₂ hD).mp hsum_eq
  have hrelN : (a₁ * a₂) * D = N * (b₁ * b₂) :=
    (div_eq_div_iff_mul_eq_mul hb₁₂ hD).mp hprod_eq
  -- Show `b₁ * b₂ ∣ D`
  have hdvd : b₁ * b₂ ∣ D := by
    set g := EuclideanDomain.gcd (b₁ * b₂) D
    have hg0 : g ≠ 0 := fun h => hD ((EuclideanDomain.gcd_eq_zero_iff.mp h).2)
    obtain ⟨B', hB'⟩ := EuclideanDomain.gcd_dvd_left (b₁ * b₂) D
    obtain ⟨D', hD'⟩ := EuclideanDomain.gcd_dvd_right (b₁ * b₂) D
    have hcop' : IsCoprime B' D' := by
      refine ⟨EuclideanDomain.gcdA (b₁ * b₂) D, EuclideanDomain.gcdB (b₁ * b₂) D, ?_⟩
      apply mul_left_cancel₀ hg0
      have hbez := EuclideanDomain.gcd_eq_gcd_ab (b₁ * b₂) D
      calc g * (EuclideanDomain.gcdA (b₁ * b₂) D * B' + EuclideanDomain.gcdB (b₁ * b₂) D * D')
          = (g * B') * EuclideanDomain.gcdA (b₁ * b₂) D +
            (g * D') * EuclideanDomain.gcdB (b₁ * b₂) D := by ring
        _ = (b₁ * b₂) * EuclideanDomain.gcdA (b₁ * b₂) D +
            D * EuclideanDomain.gcdB (b₁ * b₂) D := by rw [← hB', ← hD']
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    have hB'_unit : IsUnit B' := by
      by_contra hnu
      have hB'0 : B' ≠ 0 := fun h => hb₁₂ (by rw [hB', h, mul_zero])
      obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hB'0
      have hq : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
      have hq_ndvd_D' : ¬ q ∣ D' := fun h => hq.not_unit (hcop'.isUnit_of_dvd' hq_dvd h)
      have hB'M : B' ∣ (a₁ * b₂ + a₂ * b₁) * D' := by
        refine ⟨M, mul_left_cancel₀ hg0 ?_⟩
        calc g * ((a₁ * b₂ + a₂ * b₁) * D') = (a₁ * b₂ + a₂ * b₁) * (g * D') := by ring
          _ = (a₁ * b₂ + a₂ * b₁) * D := by rw [← hD']
          _ = M * (b₁ * b₂) := hrelM
          _ = M * (g * B') := by rw [hB']
          _ = g * (B' * M) := by ring
      have hB'N : B' ∣ (a₁ * a₂) * D' := by
        refine ⟨N, mul_left_cancel₀ hg0 ?_⟩
        calc g * ((a₁ * a₂) * D') = (a₁ * a₂) * (g * D') := by ring
          _ = (a₁ * a₂) * D := by rw [← hD']
          _ = N * (b₁ * b₂) := hrelN
          _ = N * (g * B') := by rw [hB']
          _ = g * (B' * N) := by ring
      have hq_M : q ∣ a₁ * b₂ + a₂ * b₁ :=
        (hq.dvd_or_dvd (dvd_trans hq_dvd hB'M)).resolve_right hq_ndvd_D'
      have hq_N : q ∣ a₁ * a₂ :=
        (hq.dvd_or_dvd (dvd_trans hq_dvd hB'N)).resolve_right hq_ndvd_D'
      have hq_B : q ∣ b₁ * b₂ := by
        rw [hB']
        exact dvd_mul_of_dvd_right hq_dvd g
      exact isCoprime_of_quad_coeffs hc₁ hc₂ hq hq_B hq_M hq_N
    obtain ⟨u, hu⟩ := hB'_unit
    refine ⟨D' * (u⁻¹ : F[X]ˣ), ?_⟩
    calc D = g * D' := hD'
      _ = g * (B' * (u⁻¹ : F[X]ˣ)) * D' := by rw [← hu]; simp
      _ = (g * B') * (D' * (u⁻¹ : F[X]ˣ)) := by ring
      _ = b₁ * b₂ * (D' * (u⁻¹ : F[X]ˣ)) := by rw [← hB']
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c ≠ 0 := fun h => hD (by rw [hc, h, mul_zero])
  have hM_eq : M = (a₁ * b₂ + a₂ * b₁) * c := by
    apply mul_left_cancel₀ hb₁₂
    calc b₁ * b₂ * M = M * (b₁ * b₂) := mul_comm _ _
      _ = (a₁ * b₂ + a₂ * b₁) * D := hrelM.symm
      _ = (a₁ * b₂ + a₂ * b₁) * (b₁ * b₂ * c) := by rw [hc]
      _ = b₁ * b₂ * ((a₁ * b₂ + a₂ * b₁) * c) := by ring
  have hN_eq : N = (a₁ * a₂) * c := by
    apply mul_left_cancel₀ hb₁₂
    calc b₁ * b₂ * N = N * (b₁ * b₂) := mul_comm _ _
      _ = (a₁ * a₂) * D := hrelN.symm
      _ = (a₁ * a₂) * (b₁ * b₂ * c) := by rw [hc]
      _ = b₁ * b₂ * ((a₁ * a₂) * c) := by ring
  -- Compare degrees in all 4 cases
  dsimp only [rdeg]
  by_cases h1 : a₁.natDegree ≤ b₁.natDegree <;> by_cases h2 : a₂.natDegree ≤ b₂.natDegree
  · rw [max_eq_right h1, max_eq_right h2]
    refine le_trans ?_ (le_max_left _ _)
    rw [hc, Polynomial.natDegree_mul hb₁₂ hc0, Polynomial.natDegree_mul hb₁ hb₂]
    omega
  · push Not at h2
    have ha₂0 : a₂ ≠ 0 := fun h => by simp [h] at h2
    rw [max_eq_right h1, max_eq_left h2.le]
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    have hlt : (a₁ * b₂).natDegree < (a₂ * b₁).natDegree := by
      by_cases ha₁0 : a₁ = 0
      · rw [ha₁0, zero_mul, Polynomial.natDegree_zero, Polynomial.natDegree_mul ha₂0 hb₁]
        omega
      · rw [Polynomial.natDegree_mul ha₁0 hb₂, Polynomial.natDegree_mul ha₂0 hb₁]
        omega
    have hne : a₁ * b₂ + a₂ * b₁ ≠ 0 := by
      intro h0
      have : a₁ * b₂ = -(a₂ * b₁) := eq_neg_of_add_eq_zero_left h0
      have hdeg := congrArg Polynomial.natDegree this
      rw [Polynomial.natDegree_neg] at hdeg
      omega
    rw [hM_eq, Polynomial.natDegree_mul hne hc0, Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,
      Polynomial.natDegree_mul ha₂0 hb₁]
    omega
  · push Not at h1
    have ha₁0 : a₁ ≠ 0 := fun h => by simp [h] at h1
    rw [max_eq_left h1.le, max_eq_right h2]
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    have hlt : (a₂ * b₁).natDegree < (a₁ * b₂).natDegree := by
      by_cases ha₂0 : a₂ = 0
      · rw [ha₂0, zero_mul, Polynomial.natDegree_zero, Polynomial.natDegree_mul ha₁0 hb₂]
        omega
      · rw [Polynomial.natDegree_mul ha₁0 hb₂, Polynomial.natDegree_mul ha₂0 hb₁]
        omega
    have hne : a₁ * b₂ + a₂ * b₁ ≠ 0 := by
      intro h0
      have : a₂ * b₁ = -(a₁ * b₂) := eq_neg_of_add_eq_zero_right h0
      have hdeg := congrArg Polynomial.natDegree this
      rw [Polynomial.natDegree_neg] at hdeg
      omega
    rw [hM_eq, Polynomial.natDegree_mul hne hc0, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_mul ha₁0 hb₂]
    omega
  · push Not at h1 h2
    have ha₁0 : a₁ ≠ 0 := fun h => by simp [h] at h1
    have ha₂0 : a₂ ≠ 0 := fun h => by simp [h] at h2
    rw [max_eq_left h1.le, max_eq_left h2.le]
    refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [hN_eq, Polynomial.natDegree_mul (mul_ne_zero ha₁0 ha₂0) hc0, Polynomial.natDegree_mul ha₁0 ha₂0]
    omega

end RatFuncDeg

/-! ## Section 2: Quadratic Function Field Extension and Manin's Inequality -/

section ShortWeierstrass

variable {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) (A B : ZMod p)
  (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)

private lemma two_ne_zero_zmod (hp3 : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma three_ne_zero_zmod (hp3 : 3 < p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
  have := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma odd_prime_of_three_lt (hp3 : 3 < p) : Odd p :=
  hp.out.odd_of_ne_two (by omega)

/-- The cubic `f(X) = X³ + A X + B ∈ 𝔽_p[X]`. -/
private noncomputable def fPoly (A B : ZMod p) : (ZMod p)[X] :=
  X ^ 3 + C A * X + C B

private lemma natDegree_fPoly (A B : ZMod p) : (fPoly A B).natDegree = 3 := by
  unfold fPoly
  compute_degree!

private lemma fPoly_ne_zero (A B : ZMod p) : fPoly A B ≠ 0 := by
  intro h
  have := natDegree_fPoly A B
  rw [h, natDegree_zero] at this
  omega

private noncomputable def fK (A B : ZMod p) : RatFunc (ZMod p) :=
  algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (fPoly A B)

private lemma fK_ne_zero (A B : ZMod p) : fK A B ≠ 0 :=
  mt (algebraMap_ratFunc_eq_zero_iff _).mp (fPoly_ne_zero A B)

private lemma not_isSquare_fK (A B : ZMod p) : ¬ IsSquare (fK A B) := by
  rintro ⟨r, hr⟩
  have hmul : fPoly A B * r.denom ^ 2 = r.num ^ 2 := by
    have hr' : r * r = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (r.num ^ 2) /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (r.denom ^ 2) := by
      conv_lhs => rw [← RatFunc.num_div_denom r]
      rw [div_mul_div_comm, ← sq, ← sq, map_pow, map_pow]
    have h1 : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (fPoly A B) /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) 1 =
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (r.num ^ 2) /
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (r.denom ^ 2) := by
      simp only [map_one, div_one]
      exact hr.trans hr'
    have h2 := (div_eq_div_iff_mul_eq_mul one_ne_zero (pow_ne_zero 2 (RatFunc.denom_ne_zero r))).mp h1
    simpa only [mul_one] using h2
  have hnum0 : r.num ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hmul
    rcases mul_eq_zero.mp hmul with h | h
    · exact fPoly_ne_zero A B h
    · exact pow_ne_zero 2 (RatFunc.denom_ne_zero r) h
  have hdeg := congrArg Polynomial.natDegree hmul
  rw [Polynomial.natDegree_mul (fPoly_ne_zero A B) (pow_ne_zero 2 (RatFunc.denom_ne_zero r)),
    natDegree_fPoly, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg
  omega

private noncomputable def minPolyL (A B : ZMod p) : (RatFunc (ZMod p))[X] :=
  X ^ 2 - C (fK A B)

private lemma natDegree_minPolyL (A B : ZMod p) : (minPolyL A B).natDegree = 2 := by
  unfold minPolyL
  compute_degree!

private lemma monic_minPolyL (A B : ZMod p) : (minPolyL A B).Monic := by
  unfold minPolyL
  exact Polynomial.monic_X_pow_sub_C (fK A B) (by decide)

private lemma irreducible_minPolyL (A B : ZMod p) : Irreducible (minPolyL A B) := by
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three]
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [Polynomial.mem_roots (monic_minPolyL A B).ne_zero, Polynomial.IsRoot,
      minPolyL, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
    exact not_isSquare_fK A B ⟨r, by rw [← sq, hr]⟩
  · rw [natDegree_minPolyL]
  · rw [natDegree_minPolyL]; decide

private abbrev LField (A B : ZMod p) := AdjoinRoot (minPolyL A B)

private instance instFactIrred (A B : ZMod p) : Fact (Irreducible (minPolyL A B)) :=
  ⟨irreducible_minPolyL A B⟩

private noncomputable def eta (A B : ZMod p) : LField A B :=
  AdjoinRoot.root (minPolyL A B)

private lemma eta_sq (A B : ZMod p) :
    eta A B ^ 2 = algebraMap (RatFunc (ZMod p)) (LField A B) (fK A B) := by
  have h : AdjoinRoot.mk (minPolyL A B) (X ^ 2 - C (fK A B)) = 0 := AdjoinRoot.mk_self
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  rw [eta, AdjoinRoot.algebraMap_eq]
  exact h

private lemma eta_ne_zero (A B : ZMod p) : eta A B ≠ 0 := by
  intro h
  have hsq := eta_sq A B
  rw [h, zero_pow (by decide)] at hsq
  have h0 : fK A B = 0 := (map_eq_zero_iff _ (RingHom.injective _)).mp hsq.symm
  exact fK_ne_zero A B h0

/-- The nontrivial `K`-automorphism `σ : L →ₐ[K] L` sending `η ↦ -η`. -/
private noncomputable def sigmaL (A B : ZMod p) :
    LField A B →ₐ[RatFunc (ZMod p)] LField A B :=
  AdjoinRoot.liftAlgHom (minPolyL A B) (Algebra.ofId (RatFunc (ZMod p)) (LField A B)) (-eta A B)
    (by
      simp only [minPolyL, eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq, sub_eq_zero]
      exact eta_sq A B)

private lemma sigmaL_eta (A B : ZMod p) : sigmaL A B (eta A B) = -eta A B := by
  simp [sigmaL, eta]

private lemma sigmaL_algebraMap (A B : ZMod p) (c : RatFunc (ZMod p)) :
    sigmaL A B (algebraMap (RatFunc (ZMod p)) (LField A B) c) =
      algebraMap (RatFunc (ZMod p)) (LField A B) c :=
  AlgHom.commutes (sigmaL A B) c

private lemma exists_eq_c0_add_c1_mul_eta (A B : ZMod p) (z : LField A B) :
    ∃ c₀ c₁ : RatFunc (ZMod p),
      z = algebraMap (RatFunc (ZMod p)) (LField A B) c₀ +
          algebraMap (RatFunc (ZMod p)) (LField A B) c₁ * eta A B := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  set q := g %ₘ minPolyL A B
  have hq_mk : AdjoinRoot.mk (minPolyL A B) g = AdjoinRoot.mk (minPolyL A B) q := by
    have hdiv := Polynomial.modByMonic_add_div g (minPolyL A B)
    rw [← hdiv, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  have hq_deg : q.degree < 2 := by
    calc q.degree < (minPolyL A B).degree :=
          Polynomial.degree_modByMonic_lt g (monic_minPolyL A B)
      _ = 2 := by
          rw [Polynomial.degree_eq_natDegree (monic_minPolyL A B).ne_zero, natDegree_minPolyL]
          rfl
  have hq_eq : q = C (q.coeff 0) + C (q.coeff 1) * X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · simp only [coeff_add, coeff_C, coeff_mul_X, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
        and_false, ↓reduceIte, zero_add]
      have hlt : q.natDegree < n + 2 := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · rw [Polynomial.degree_eq_natDegree hq0] at hq_deg
          have h2 : q.natDegree < 2 := by exact_mod_cast hq_deg
          omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp [coeff_C]
  refine ⟨q.coeff 0, q.coeff 1, ?_⟩
  rw [hq_mk, hq_eq, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  simp [eta]

private lemma mem_range_algebraMap_of_sigmaL_eq (hp3 : 3 < p) (A B : ZMod p) {z : LField A B}
    (hz : sigmaL A B z = z) :
    ∃ c : RatFunc (ZMod p), algebraMap (RatFunc (ZMod p)) (LField A B) c = z := by
  obtain ⟨c₀, c₁, rfl⟩ := exists_eq_c0_add_c1_mul_eta A B z
  rw [map_add, map_mul, sigmaL_algebraMap, sigmaL_algebraMap, sigmaL_eta] at hz
  have h2 : (2 : LField A B) * (algebraMap (RatFunc (ZMod p)) (LField A B) c₁ * eta A B) = 0 := by
    linear_combination -hz
  have h2ne : (2 : LField A B) ≠ 0 := by
    intro h
    have h2K : (2 : ZMod p) = 0 := by
      have h' : algebraMap (ZMod p) (LField A B) 2 = 0 := by rw [map_ofNat]; exact h
      exact (map_eq_zero_iff _ (RingHom.injective _)).mp h'
    exact two_ne_zero_zmod hp3 h2K
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h h2ne
  · rcases mul_eq_zero.mp h with h | h
    · have hc1 : c₁ = 0 := (map_eq_zero_iff _ (RingHom.injective _)).mp h
      exact ⟨c₀, by simp [hc1]⟩
    · exact absurd h (eta_ne_zero A B)

/-- Short Weierstrass curve `y² = x³ + A x + B` over `ZMod p`. -/
private def shortCurve (A B : ZMod p) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, A, B⟩

private lemma shortCurve_Δ (A B : ZMod p) :
    (shortCurve A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
  simp [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma shortCurve_isElliptic (hp3 : 3 < p) (A B : ZMod p)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : (shortCurve A B).IsElliptic := by
  refine ⟨Units.mk0 (shortCurve A B).Δ ?_, rfl⟩
  rw [shortCurve_Δ]
  have h16 : (-16 : ZMod p) ≠ 0 := by
    have h2 := two_ne_zero_zmod hp3
    have : (-16 : ZMod p) = -(2 ^ 4) := by ring
    rw [this, neg_ne_zero]
    exact pow_ne_zero 4 h2
  exact mul_ne_zero h16 hΔ

private noncomputable abbrev shortCurveL (A B : ZMod p) : WeierstrassCurve (LField A B) :=
  (shortCurve A B).baseChange (LField A B)

private lemma shortCurveL_isElliptic (hp3 : 3 < p) (A B : ZMod p)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : (shortCurveL A B).IsElliptic := by
  have hE := shortCurve_isElliptic hp3 A B hΔ
  refine ⟨Units.mk0 (shortCurveL A B).Δ ?_, rfl⟩
  rw [shortCurveL, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  exact mt (map_eq_zero_iff _ (RingHom.injective _)).mp hE.1.ne_zero

private lemma shortCurveL_equation_iff (A B : ZMod p) (x y : LField A B) :
    (shortCurveL A B).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + algebraMap (ZMod p) (LField A B) A * x +
        algebraMap (ZMod p) (LField A B) B := by
  simp [shortCurveL, shortCurve, WeierstrassCurve.Affine.equation_iff]

private lemma shortCurveL_negY (A B : ZMod p) (x y : LField A B) :
    (shortCurveL A B).toAffine.negY x y = -y := by
  simp [shortCurveL, shortCurve, WeierstrassCurve.Affine.negY]

private lemma shortCurveL_addX (A B : ZMod p) (x₁ x₂ ℓ : LField A B) :
    (shortCurveL A B).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  simp [shortCurveL, shortCurve, WeierstrassCurve.Affine.addX]

private lemma shortCurveL_slope_of_X_ne (A B : ZMod p) {x₁ x₂ y₁ y₂ : LField A B}
    (hx : x₁ ≠ x₂) :
    (shortCurveL A B).toAffine.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) := by
  simp [WeierstrassCurve.Affine.slope_of_X_ne hx]

private lemma shortCurveL_slope_of_Y_ne (A B : ZMod p) {x y : LField A B}
    (hy : y ≠ -y) :
    (shortCurveL A B).toAffine.slope x x y y =
      (3 * x ^ 2 + algebraMap (ZMod p) (LField A B) A) / (2 * y) := by
  have hy' : y ≠ (shortCurveL A B).toAffine.negY x y := by rwa [shortCurveL_negY]
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy']
  simp [shortCurveL, shortCurve]
  ring

private noncomputable def tK : RatFunc (ZMod p) := RatFunc.X

private noncomputable def tL (A B : ZMod p) : LField A B :=
  algebraMap (RatFunc (ZMod p)) (LField A B) tK

private lemma fK_eq_poly (A B : ZMod p) :
    fK A B = tK ^ 3 + algebraMap (ZMod p) (RatFunc (ZMod p)) A * tK +
      algebraMap (ZMod p) (RatFunc (ZMod p)) B := by
  unfold fK fPoly tK
  simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X]
  simp [IsScalarTower.algebraMap_apply (ZMod p) (ZMod p)[X] (RatFunc (ZMod p))]

private lemma eta_sq_eq (A B : ZMod p) :
    eta A B ^ 2 = tL A B ^ 3 + algebraMap (ZMod p) (LField A B) A * tL A B +
      algebraMap (ZMod p) (LField A B) B := by
  rw [eta_sq, fK_eq_poly]
  simp only [map_add, map_mul, map_pow, tL]
  rw [← IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) (LField A B),
      ← IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) (LField A B)]

private lemma eta_pow_p_sq_eq (A B : ZMod p) :
    (eta A B ^ p) ^ 2 = (tL A B ^ p) ^ 3 +
      algebraMap (ZMod p) (LField A B) A * (tL A B ^ p) +
      algebraMap (ZMod p) (LField A B) B := by
  have hchar : CharP (LField A B) p :=
    charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod p) (LField A B))) p
  rw [← pow_mul, mul_comm p 2, pow_mul, eta_sq_eq, add_pow_char, add_pow_char, mul_pow,
    ← pow_mul, mul_comm 3 p, pow_mul]
  have hAp : (algebraMap (ZMod p) (LField A B) A) ^ p = algebraMap (ZMod p) (LField A B) A := by
    rw [← map_pow, ZMod.pow_card]
  have hBp : (algebraMap (ZMod p) (LField A B) B) ^ p = algebraMap (ZMod p) (LField A B) B := by
    rw [← map_pow, ZMod.pow_card]
  rw [hAp, hBp]

/-- The generic point `P = (t, η)` on `E(L)`. -/
private noncomputable def ptP (hp3 : 3 < p) (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (shortCurveL A B).toAffine.Point :=
  letI := shortCurveL_isElliptic hp3 A B hΔ
  WeierstrassCurve.Affine.Point.some (tL A B) (eta A B)
    (WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      ((shortCurveL_equation_iff A B _ _).mpr (eta_sq_eq A B)))

/-- The Frobenius point `Q = (t^p, η^p)` on `E(L)`. -/
private noncomputable def ptQ (hp3 : 3 < p) (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (shortCurveL A B).toAffine.Point :=
  letI := shortCurveL_isElliptic hp3 A B hΔ
  WeierstrassCurve.Affine.Point.some (tL A B ^ p) (eta A B ^ p)
    (WeierstrassCurve.Affine.equation_iff_nonsingular.mp
      ((shortCurveL_equation_iff A B _ _).mpr (eta_pow_p_sq_eq A B)))

/-- The sequence `R n = Q + n • P` in `E(L)`. -/
private noncomputable def ptR (hp3 : 3 < p) (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (n : ℤ) : (shortCurveL A B).toAffine.Point :=
  ptQ hp3 A B hΔ + n • ptP hp3 A B hΔ

/-- `σ` as a `ZMod p`-algebra endomorphism of `L`, inducing a group hom on `E(L)`. -/
private noncomputable def sigmaZMod (A B : ZMod p) : LField A B →ₐ[ZMod p] LField A B :=
  (sigmaL A B).restrictScalars (ZMod p)

private lemma map_sigma_ptP (hp3 : 3 < p) (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    WeierstrassCurve.Affine.Point.map (W' := (shortCurve A B).toAffine) (sigmaZMod A B)
      (ptP hp3 A B hΔ) = -ptP hp3 A B hΔ := by
  unfold ptP
  rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.neg_some]
  congr 1
  · exact sigmaL_algebraMap A B tK
  · rw [shortCurveL_negY]
    exact sigmaL_eta A B

private lemma map_sigma_ptQ (hp3 : 3 < p) (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    WeierstrassCurve.Affine.Point.map (W' := (shortCurve A B).toAffine) (sigmaZMod A B)
      (ptQ hp3 A B hΔ) = -ptQ hp3 A B hΔ := by
  unfold ptQ
  rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.neg_some]
  congr 1
  · change sigmaL A B (tL A B ^ p) = tL A B ^ p
    rw [map_pow, tL, sigmaL_algebraMap]
  · rw [shortCurveL_negY]
    change sigmaL A B (eta A B ^ p) = -(eta A B ^ p)
    rw [map_pow, sigmaL_eta, (odd_prime_of_three_lt hp3).neg_pow]

private lemma map_sigma_ptR (hp3 : 3 < p) (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (n : ℤ) :
    WeierstrassCurve.Affine.Point.map (W' := (shortCurve A B).toAffine) (sigmaZMod A B)
      (ptR hp3 A B hΔ n) = -ptR hp3 A B hΔ n := by
  unfold ptR
  rw [map_add, map_zsmul, map_sigma_ptQ, map_sigma_ptP, smul_neg, neg_add]

/-- Every nonzero point `R n` has its `x`-coordinate in `K = RatFunc (ZMod p)`. -/
private lemma ptR_x_mem_K (hp3 : 3 < p) (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (n : ℤ) {x y : LField A B} {h : (shortCurveL A B).toAffine.Nonsingular x y}
    (hR : ptR hp3 A B hΔ n = .some x y h) :
    ∃ xK : RatFunc (ZMod p), algebraMap (RatFunc (ZMod p)) (LField A B) xK = x := by
  have hsig := map_sigma_ptR hp3 A B hΔ n
  rw [hR, WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.neg_some] at hsig
  have hx : sigmaL A B x = x := (WeierstrassCurve.Affine.Point.some.inj hsig).1
  exact mem_range_algebraMap_of_sigmaL_eq hp3 A B hx

/-- Degree of the `x`-coordinate of an arbitrary point `S ∈ E(L)` whose `x`-coordinate lies in `K`
(and `0` if `S = 0` or `x ∉ K`). -/
private noncomputable def ptDeg (A B : ZMod p) (S : (shortCurveL A B).toAffine.Point) : ℕ :=
  match S with
  | .zero => 0
  | .some x _ _ =>
    if h : ∃ xK : RatFunc (ZMod p), algebraMap (RatFunc (ZMod p)) (LField A B) xK = x
    then rdeg h.choose
    else 0

private lemma ptDeg_zero (A B : ZMod p) : ptDeg A B 0 = 0 := rfl

private lemma ptDeg_some_of_eq (A B : ZMod p) {x y : LField A B}
    {h : (shortCurveL A B).toAffine.Nonsingular x y} {xK : RatFunc (ZMod p)}
    (hx : algebraMap (RatFunc (ZMod p)) (LField A B) xK = x) :
    ptDeg A B (.some x y h) = rdeg xK := by
  have hex : ∃ c : RatFunc (ZMod p), algebraMap (RatFunc (ZMod p)) (LField A B) c = x := ⟨xK, hx⟩
  simp only [ptDeg, dif_pos hex]
  congr 1
  exact RingHom.injective (algebraMap (RatFunc (ZMod p)) (LField A B)) (hex.choose_spec.trans hx.symm)

private lemma ptDeg_neg (A B : ZMod p) (S : (shortCurveL A B).toAffine.Point) :
    ptDeg A B (-S) = ptDeg A B S := by
  cases S with
  | zero => rfl
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    rfl

private noncomputable def dSeq (hp3 : 3 < p) (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (n : ℤ) : ℕ :=
  ptDeg A B (ptR hp3 A B hΔ n)

private lemma ptDeg_ptP (hp3 : 3 < p) (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ptDeg A B (ptP hp3 A B hΔ) = 1 := by
  unfold ptP
  rw [ptDeg_some_of_eq A B (show algebraMap (RatFunc (ZMod p)) (LField A B) tK = tL A B from rfl)]
  have htK : tK = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) X := by
    simp [tK, RatFunc.algebraMap_X]
  rw [htK, rdeg_algebraMap, natDegree_X]

private lemma dSeq_zero (hp3 : 3 < p) (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    dSeq hp3 A B hΔ 0 = p := by
  unfold dSeq ptR
  rw [zero_zsmul, add_zero]
  unfold ptQ
  have hx : algebraMap (RatFunc (ZMod p)) (LField A B) (tK ^ p) = tL A B ^ p := by
    simp [tL]
  rw [ptDeg_some_of_eq A B hx]
  have htKp : tK ^ p = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (X ^ p) := by
    simp [tK, RatFunc.algebraMap_X]
  rw [htKp, rdeg_algebraMap, natDegree_X_pow]

private lemma ptDeg_two_ptP_le (hp3 : 3 < p) (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ptDeg A B (ptP hp3 A B hΔ + ptP hp3 A B hΔ) ≤ 4 := by
  have hy_ne : eta A B ≠ -eta A B := by
    intro h
    have h2 : (2 : LField A B) * eta A B = 0 := by linear_combination h
    have h2ne : (2 : LField A B) ≠ 0 := by
      intro h0
      have : (2 : ZMod p) = 0 :=
        (map_eq_zero_iff _ (RingHom.injective (algebraMap (ZMod p) (LField A B)))).mp
          (by rw [map_ofNat]; exact h0)
      exact two_ne_zero_zmod hp3 this
    rcases mul_eq_zero.mp h2 with h0 | h0
    · exact h2ne h0
    · exact eta_ne_zero A B h0
  have hy_ne' : eta A B ≠ (shortCurveL A B).toAffine.negY (tL A B) (eta A B) := by
    rwa [shortCurveL_negY]
  unfold ptP
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne']
  -- Express x(2P) as a rational function in K of degree ≤ 4
  let numP : (ZMod p)[X] := X ^ 4 - C (2 * A) * X ^ 2 - C (8 * B) * X + C (A ^ 2)
  let denP : (ZMod p)[X] := C 4 * fPoly A B
  have hden0 : denP ≠ 0 := by
    have h4 : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 ^ 2 := by ring
      rw [this]
      exact pow_ne_zero 2 (two_ne_zero_zmod hp3)
    exact mul_ne_zero (C_ne_zero.mpr h4) (fPoly_ne_zero A B)
  have hx_eq : algebraMap (RatFunc (ZMod p)) (LField A B)
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) numP /
       algebraMap (ZMod p)[X] (RatFunc (ZMod p)) denP) =
      (shortCurveL A B).toAffine.addX (tL A B) (tL A B)
        ((shortCurveL A B).toAffine.slope (tL A B) (tL A B) (eta A B) (eta A B)) := by
    rw [shortCurveL_addX, shortCurveL_slope_of_Y_ne A B hy_ne]
    have h2ne : (2 : LField A B) ≠ 0 := by
      intro h0
      have : (2 : ZMod p) = 0 :=
        (map_eq_zero_iff _ (RingHom.injective (algebraMap (ZMod p) (LField A B)))).mp
          (by rw [map_ofNat]; exact h0)
      exact two_ne_zero_zmod hp3 this
    have hC : ∀ c : ZMod p, algebraMap (RatFunc (ZMod p)) (LField A B)
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (C c)) = algebraMap (ZMod p) (LField A B) c := by
      intro c
      rw [← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply (ZMod p) (ZMod p)[X] (RatFunc (ZMod p)),
        ← IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) (LField A B)]
    have hnum_map : algebraMap (RatFunc (ZMod p)) (LField A B)
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) numP) =
        tL A B ^ 4 - 2 * algebraMap (ZMod p) (LField A B) A * tL A B ^ 2 -
        8 * algebraMap (ZMod p) (LField A B) B * tL A B +
        algebraMap (ZMod p) (LField A B) A ^ 2 := by
      simp only [numP, map_add, map_sub, map_mul, map_pow, RatFunc.algebraMap_X, hC, map_ofNat]
      rfl
    have hden_map : algebraMap (RatFunc (ZMod p)) (LField A B)
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) denP) =
        4 * eta A B ^ 2 := by
      simp only [denP, map_mul, hC, map_ofNat]
      exact congrArg (4 * ·) (eta_sq A B).symm
    rw [map_div₀, hnum_map, hden_map, div_pow, mul_pow, show (2 : LField A B) ^ 2 = 4 by ring]
    have hη0 := eta_ne_zero A B
    have h4 : (4 : LField A B) ≠ 0 := by
      have : (4 : LField A B) = 2 ^ 2 := by ring
      rw [this]; exact pow_ne_zero 2 h2ne
    field_simp [h4, hη0]
    linear_combination 8 * tL A B * eta_sq_eq A B
  rw [ptDeg_some_of_eq A B hx_eq]
  refine (rdeg_div_le numP denP hden0).trans (max_le ?_ ?_)
  · dsimp only [numP]; compute_degree!
  · dsimp only [denP, fPoly]; compute_degree!

/-- **Manin's Quadratic Inequality**: `d(n + 1) + d(n - 1) ≤ 2 d(n) + 2` for all `n : ℤ`. -/
private lemma manin_ineq (hp3 : 3 < p) (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (n : ℤ) :
    dSeq hp3 A B hΔ (n + 1) + dSeq hp3 A B hΔ (n - 1) ≤ 2 * dSeq hp3 A B hΔ n + 2 := by
  have hRp : ptR hp3 A B hΔ (n + 1) = ptR hp3 A B hΔ n + ptP hp3 A B hΔ := by
    unfold ptR; rw [add_zsmul, one_zsmul, ← add_assoc]
  have hRm : ptR hp3 A B hΔ (n - 1) = ptR hp3 A B hΔ n + (-ptP hp3 A B hΔ) := by
    unfold ptR; rw [sub_eq_add_neg, add_zsmul, neg_zsmul, one_zsmul, ← add_assoc]
  unfold dSeq
  rw [hRp, hRm]
  cases hRn : ptR hp3 A B hΔ n with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add, zero_add, ptDeg_zero, ptDeg_neg, ptDeg_ptP]
  | some x y h =>
    by_cases hx : x = tL A B
    · -- Either `R n = P` or `R n = -P`
      have hP_eq : ptR hp3 A B hΔ n = ptP hp3 A B hΔ ∨ ptR hp3 A B hΔ n = -ptP hp3 A B hΔ := by
        rw [hRn]
        unfold ptP
        exact WeierstrassCurve.Affine.Point.X_eq_iff.mp hx
      rcases hP_eq with hEq | hEq
      · rw [← hRn, hEq, add_neg_cancel, ptDeg_zero, ptDeg_ptP]
        have := ptDeg_two_ptP_le hp3 A B hΔ
        omega
      · rw [← hRn, hEq, neg_add_cancel, ptDeg_zero, ptDeg_neg, ptDeg_ptP]
        have hneg2 : -ptP hp3 A B hΔ + -ptP hp3 A B hΔ = -(ptP hp3 A B hΔ + ptP hp3 A B hΔ) := by
          abel
        rw [hneg2, ptDeg_neg]
        have := ptDeg_two_ptP_le hp3 A B hΔ
        omega
    · -- General case: `x ≠ tL`
      obtain ⟨xK, hxK⟩ := ptR_x_mem_K hp3 A B hΔ n hRn
      have hRn_deg : ptDeg A B (.some x y h) = rdeg xK := ptDeg_some_of_eq A B hxK
      -- Compute `R n + P` and `R n + (-P)`
      let hPns : (shortCurveL A B).toAffine.Nonsingular (tL A B) (eta A B) :=
        letI := shortCurveL_isElliptic hp3 A B hΔ
        WeierstrassCurve.Affine.equation_iff_nonsingular.mp
          ((shortCurveL_equation_iff A B _ _).mpr (eta_sq_eq A B))
      have hP_def : ptP hp3 A B hΔ = .some (tL A B) (eta A B) hPns := rfl
      have hnegP_def : -ptP hp3 A B hΔ = .some (tL A B) (-eta A B)
          ((shortCurveL_negY A B (tL A B) (eta A B)) ▸
            (WeierstrassCurve.Affine.nonsingular_neg ..).mpr hPns) := by
        rw [hP_def, WeierstrassCurve.Affine.Point.neg_some]
        congr 1
        exact shortCurveL_negY A B (tL A B) (eta A B)
      have hRp' : ptR hp3 A B hΔ (n + 1) =
          .some ((shortCurveL A B).toAffine.addX x (tL A B)
              ((shortCurveL A B).toAffine.slope x (tL A B) y (eta A B)))
            ((shortCurveL A B).toAffine.addY x (tL A B) y
              ((shortCurveL A B).toAffine.slope x (tL A B) y (eta A B)))
            (WeierstrassCurve.Affine.nonsingular_add h hPns fun hxy => hx hxy.left) := by
        rw [hRp, hRn, hP_def, WeierstrassCurve.Affine.Point.add_of_X_ne hx]
      have hRm' : ptR hp3 A B hΔ (n - 1) =
          .some ((shortCurveL A B).toAffine.addX x (tL A B)
              ((shortCurveL A B).toAffine.slope x (tL A B) y (-eta A B)))
            ((shortCurveL A B).toAffine.addY x (tL A B) y
              ((shortCurveL A B).toAffine.slope x (tL A B) y (-eta A B)))
            (WeierstrassCurve.Affine.nonsingular_add h
              ((shortCurveL_negY A B (tL A B) (eta A B)) ▸
                (WeierstrassCurve.Affine.nonsingular_neg ..).mpr hPns)
              fun hxy => hx hxy.left) := by
        rw [hRm, hRn, hnegP_def, WeierstrassCurve.Affine.Point.add_of_X_ne hx]
      obtain ⟨x₁K, hx₁K⟩ := ptR_x_mem_K hp3 A B hΔ (n + 1) hRp'
      obtain ⟨x₂K, hx₂K⟩ := ptR_x_mem_K hp3 A B hΔ (n - 1) hRm'
      rw [hP_def, WeierstrassCurve.Affine.Point.add_of_X_ne hx, ← hP_def, hnegP_def,
        WeierstrassCurve.Affine.Point.add_of_X_ne hx, ptDeg_some_of_eq A B hx₁K,
        ptDeg_some_of_eq A B hx₂K, hRn_deg]
      -- Set up polynomial representations `u / v = xK`
      set u := xK.num
      set v := xK.denom
      have hv0 : v ≠ 0 := RatFunc.denom_ne_zero xK
      have huv_eq : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) u /
          algebraMap (ZMod p)[X] (RatFunc (ZMod p)) v = xK := RatFunc.num_div_denom xK
      let D : (ZMod p)[X] := (u - X * v) ^ 2
      let M : (ZMod p)[X] :=
        C 2 * (X * u ^ 2 + (X ^ 2 + C A) * u * v + C A * X * v ^ 2 + C (2 * B) * v ^ 2)
      let N : (ZMod p)[X] :=
        (X * u - C A * v) ^ 2 - C (4 * B) * (u * v + X * v ^ 2)
      have hD0 : D ≠ 0 := by
        intro h0
        have hlin : u - X * v = 0 := eq_zero_of_pow_eq_zero h0
        have hu_eq : u = X * v := sub_eq_zero.mp hlin
        have hxK_eq : xK = tK := by
          rw [← huv_eq, hu_eq, map_mul, mul_div_cancel_right₀ _ (mt (algebraMap_ratFunc_eq_zero_iff v).mp hv0)]
          simp [tK, RatFunc.algebraMap_X]
        exact hx (by rw [← hxK, hxK_eq]; rfl)
      -- Verify algebraic identities in L for `x₁ + x₂` and `x₁ * x₂`
      have hxt : x - tL A B ≠ 0 := sub_ne_zero.mpr hx
      have hy_sq : y ^ 2 = x ^ 3 + algebraMap (ZMod p) (LField A B) A * x +
          algebraMap (ZMod p) (LField A B) B :=
        (shortCurveL_equation_iff A B x y).mp h.1
      have hsum_L : algebraMap (RatFunc (ZMod p)) (LField A B) (x₁K + x₂K) =
          algebraMap (RatFunc (ZMod p)) (LField A B)
            (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) M /
             algebraMap (ZMod p)[X] (RatFunc (ZMod p)) D) := by
        rw [map_add, hx₁K, hx₂K, shortCurveL_addX, shortCurveL_addX,
          shortCurveL_slope_of_X_ne A B hx, shortCurveL_slope_of_X_ne A B hx]
        set AL := algebraMap (ZMod p) (LField A B) A
        set BL := algebraMap (ZMod p) (LField A B) B
        set uL := algebraMap (RatFunc (ZMod p)) (LField A B) (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) u)
        set vL := algebraMap (RatFunc (ZMod p)) (LField A B) (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) v)
        have hvL0 : vL ≠ 0 :=
          mt (map_eq_zero_iff _ (RingHom.injective _)).mp (mt (algebraMap_ratFunc_eq_zero_iff v).mp hv0)
        have hx_uv : x = uL / vL := by
          rw [← hxK, ← huv_eq, map_div₀]
        have huv_t : uL - tL A B * vL ≠ 0 := by
          intro h0
          apply hxt
          rw [hx_uv, div_sub' hvL0, div_eq_zero_iff]
          left; linear_combination h0
        have hC : ∀ c : ZMod p, algebraMap (RatFunc (ZMod p)) (LField A B)
            (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (C c)) = algebraMap (ZMod p) (LField A B) c := by
          intro c
          rw [← Polynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply (ZMod p) (ZMod p)[X] (RatFunc (ZMod p)),
            ← IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) (LField A B)]
        have hM_L : algebraMap (RatFunc (ZMod p)) (LField A B)
            (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) M) =
            2 * (tL A B * uL ^ 2 + (tL A B ^ 2 + AL) * uL * vL + AL * tL A B * vL ^ 2 + 2 * BL * vL ^ 2) := by
          simp only [M, map_add, map_mul, map_pow, RatFunc.algebraMap_X, hC, map_ofNat]
          change 2 * (tL A B * uL ^ 2 + (tL A B ^ 2 + AL) * uL * vL + AL * tL A B * vL ^ 2 +
            2 * BL * vL ^ 2) = _
          rfl
        have hD_L : algebraMap (RatFunc (ZMod p)) (LField A B)
            (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) D) = (uL - tL A B * vL) ^ 2 := by
          simp only [D, map_pow, map_sub, map_mul, RatFunc.algebraMap_X]
          rfl
        rw [map_div₀, hM_L, hD_L]
        have h1 : ((y - eta A B) / (x - tL A B)) ^ 2 - x - tL A B +
            (((y - -eta A B) / (x - tL A B)) ^ 2 - x - tL A B) =
            2 * (x * tL A B * (x + tL A B) + AL * (x + tL A B) + 2 * BL) / (x - tL A B) ^ 2 := by
          field_simp [hxt]
          linear_combination 2 * hy_sq + 2 * eta_sq_eq A B
        rw [h1, hx_uv]
        field_simp [hvL0, huv_t]
        ring
      have hprod_L : algebraMap (RatFunc (ZMod p)) (LField A B) (x₁K * x₂K) =
          algebraMap (RatFunc (ZMod p)) (LField A B)
            (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) N /
             algebraMap (ZMod p)[X] (RatFunc (ZMod p)) D) := by
        rw [map_mul, hx₁K, hx₂K, shortCurveL_addX, shortCurveL_addX,
          shortCurveL_slope_of_X_ne A B hx, shortCurveL_slope_of_X_ne A B hx]
        set AL := algebraMap (ZMod p) (LField A B) A
        set BL := algebraMap (ZMod p) (LField A B) B
        set uL := algebraMap (RatFunc (ZMod p)) (LField A B) (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) u)
        set vL := algebraMap (RatFunc (ZMod p)) (LField A B) (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) v)
        have hvL0 : vL ≠ 0 :=
          mt (map_eq_zero_iff _ (RingHom.injective _)).mp (mt (algebraMap_ratFunc_eq_zero_iff v).mp hv0)
        have hx_uv : x = uL / vL := by
          rw [← hxK, ← huv_eq, map_div₀]
        have huv_t : uL - tL A B * vL ≠ 0 := by
          intro h0
          apply hxt
          rw [hx_uv, div_sub' hvL0, div_eq_zero_iff]
          left; linear_combination h0
        have hC : ∀ c : ZMod p, algebraMap (RatFunc (ZMod p)) (LField A B)
            (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (C c)) = algebraMap (ZMod p) (LField A B) c := by
          intro c
          rw [← Polynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply (ZMod p) (ZMod p)[X] (RatFunc (ZMod p)),
            ← IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) (LField A B)]
        have hN_L : algebraMap (RatFunc (ZMod p)) (LField A B)
            (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) N) =
            (tL A B * uL - AL * vL) ^ 2 - 4 * BL * (uL * vL + tL A B * vL ^ 2) := by
          simp only [N, map_add, map_sub, map_mul, map_pow, RatFunc.algebraMap_X, hC, map_ofNat]
          rfl
        have hD_L : algebraMap (RatFunc (ZMod p)) (LField A B)
            (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) D) = (uL - tL A B * vL) ^ 2 := by
          simp only [D, map_pow, map_sub, map_mul, RatFunc.algebraMap_X]
          rfl
        rw [map_div₀, hN_L, hD_L]
        have h1 : (((y - eta A B) / (x - tL A B)) ^ 2 - x - tL A B) *
            (((y - -eta A B) / (x - tL A B)) ^ 2 - x - tL A B) =
            ((x * tL A B - AL) ^ 2 - 4 * BL * (x + tL A B)) / (x - tL A B) ^ 2 := by
          field_simp [hxt]
          have hsq1 : (y - eta A B) ^ 2 * (y - -eta A B) ^ 2 = (y ^ 2 - eta A B ^ 2) ^ 2 := by ring
          have hsq2 : (y - eta A B) ^ 2 + (y - -eta A B) ^ 2 = 2 * (y ^ 2 + eta A B ^ 2) := by ring
          have hdiff : y ^ 2 - eta A B ^ 2 = (x - tL A B) * (x ^ 2 + x * tL A B + tL A B ^ 2 + AL) := by
            linear_combination hy_sq - eta_sq_eq A B
          have hsum2 : y ^ 2 + eta A B ^ 2 = x ^ 3 + tL A B ^ 3 + AL * (x + tL A B) + 2 * BL := by
            linear_combination hy_sq + eta_sq_eq A B
          linear_combination hsq1 + (y ^ 2 - eta A B ^ 2 + (x - tL A B) * (x ^ 2 + x * tL A B + tL A B ^ 2 + AL)) * hdiff -
            (x + tL A B) * (x - tL A B) ^ 2 * hsq2 - 2 * (x + tL A B) * (x - tL A B) ^ 2 * hsum2
        rw [h1, hx_uv]
        field_simp [hvL0, huv_t]
      have hsum_K : x₁K + x₂K =
          algebraMap (ZMod p)[X] (RatFunc (ZMod p)) M /
          algebraMap (ZMod p)[X] (RatFunc (ZMod p)) D :=
        RingHom.injective (algebraMap (RatFunc (ZMod p)) (LField A B)) hsum_L
      have hprod_K : x₁K * x₂K =
          algebraMap (ZMod p)[X] (RatFunc (ZMod p)) N /
          algebraMap (ZMod p)[X] (RatFunc (ZMod p)) D :=
        RingHom.injective (algebraMap (RatFunc (ZMod p)) (LField A B)) hprod_L
      refine (rdeg_add_rdeg_le_of_sum_prod x₁K x₂K M N D hD0 hsum_K hprod_K).trans ?_
      have hu_le : u.natDegree ≤ rdeg xK := le_max_left _ _
      have hv_le : v.natDegree ≤ rdeg xK := le_max_right _ _
      have hD_le : D.natDegree ≤ 2 * rdeg xK + 2 := by
        dsimp only [D]
        have hsub_le : (u - X * v).natDegree ≤ rdeg xK + 1 := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) ?_)
          refine (Polynomial.natDegree_mul_le).trans ?_
          rw [natDegree_X]; omega
        exact (Polynomial.natDegree_pow_le).trans (by omega)
      have hM_le : M.natDegree ≤ 2 * rdeg xK + 2 := by
        dsimp only [M]
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [natDegree_C, zero_add]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
            · refine (Polynomial.natDegree_mul_le).trans ?_
              rw [natDegree_X]; have := Polynomial.natDegree_pow_le (p := u) (n := 2); omega
            · refine (Polynomial.natDegree_mul_le).trans ?_
              refine le_trans (add_le_add Polynomial.natDegree_mul_le le_rfl) ?_
              have h2 : (X ^ 2 + C A).natDegree ≤ 2 := by compute_degree!
              omega
          · refine (Polynomial.natDegree_mul_le).trans ?_
            refine le_trans (add_le_add Polynomial.natDegree_mul_le (Polynomial.natDegree_pow_le)) ?_
            rw [natDegree_C, natDegree_X]; omega
        · refine (Polynomial.natDegree_mul_le).trans ?_
          rw [natDegree_C, zero_add]
          have := Polynomial.natDegree_pow_le (p := v) (n := 2); omega
      have hN_le : N.natDegree ≤ 2 * rdeg xK + 2 := by
        dsimp only [N]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · have h1 : (X * u - C A * v).natDegree ≤ rdeg xK + 1 := by
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
            · refine (Polynomial.natDegree_mul_le).trans ?_
              rw [natDegree_X]; omega
            · refine (Polynomial.natDegree_mul_le).trans ?_
              rw [natDegree_C]; omega
          exact (Polynomial.natDegree_pow_le).trans (by omega)
        · refine (Polynomial.natDegree_mul_le).trans ?_
          rw [natDegree_C, zero_add]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact (Polynomial.natDegree_mul_le).trans (by omega)
          · refine (Polynomial.natDegree_mul_le).trans ?_
            rw [natDegree_X]
            have := Polynomial.natDegree_pow_le (p := v) (n := 2); omega
      exact max_le hD_le (max_le hM_le hN_le)

/-! ## Section 3: Computing `d(1) = 2p + 1 - N` via Root Cancellation -/

/-- Number of affine `𝔽_p`-points on `y² = x³ + A x + B`. -/
private noncomputable def shortPointCount (A B : ZMod p) : ℕ :=
  (Finset.univ.filter (fun P : ZMod p × ZMod p => P.2 ^ 2 = (fPoly A B).eval P.1)).card

/-- Number of `y ∈ 𝔽_p` with `y² = f(α)`. -/
private noncomputable def fiberCount (A B : ZMod p) (α : ZMod p) : ℕ :=
  (Finset.univ.filter (fun y : ZMod p => y ^ 2 = (fPoly A B).eval α)).card

private lemma shortPointCount_eq_sum_fiber (A B : ZMod p) :
    shortPointCount A B = ∑ α : ZMod p, fiberCount A B α := by
  unfold shortPointCount fiberCount
  rw [show (Finset.univ : Finset (ZMod p × ZMod p)) = Finset.univ ×ˢ Finset.univ from rfl]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.card_filter]

private lemma fiberCount_le_two (A B : ZMod p) (α : ZMod p) : fiberCount A B α ≤ 2 := by
  unfold fiberCount
  by_cases hex : ∃ y : ZMod p, y ^ 2 = (fPoly A B).eval α
  · obtain ⟨y, hy⟩ := hex
    have hsub : Finset.univ.filter (fun z : ZMod p => z ^ 2 = (fPoly A B).eval α) ⊆ {y, -y} := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hsq : z ^ 2 = y ^ 2 := hz.trans hy.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · push Not at hex
    have hempty : Finset.univ.filter (fun z : ZMod p => z ^ 2 = (fPoly A B).eval α) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z _; exact hex z
    rw [hempty, Finset.card_empty]
    omega

private lemma shortPointCount_le_two_mul_p (A B : ZMod p) :
    shortPointCount A B ≤ 2 * p := by
  rw [shortPointCount_eq_sum_fiber]
  calc ∑ α : ZMod p, fiberCount A B α ≤ ∑ _α : ZMod p, 2 :=
        Finset.sum_le_sum fun α _ => fiberCount_le_two A B α
    _ = 2 * p := by simp [ZMod.card, mul_comm]

private lemma fiberCount_cases (hp3 : 3 < p) (A B : ZMod p) (α : ZMod p) :
    (fiberCount A B α = 0 ∧ ¬ IsSquare ((fPoly A B).eval α)) ∨
    (fiberCount A B α = 1 ∧ (fPoly A B).eval α = 0) ∨
    (fiberCount A B α = 2 ∧ (fPoly A B).eval α ≠ 0 ∧ IsSquare ((fPoly A B).eval α)) := by
  unfold fiberCount
  by_cases h0 : (fPoly A B).eval α = 0
  · right; left
    refine ⟨?_, h0⟩
    have hset : Finset.univ.filter (fun y : ZMod p => y ^ 2 = (fPoly A B).eval α) = {0} := by
      ext y; simp [h0]
    rw [hset, Finset.card_singleton]
  · by_cases hsq : IsSquare ((fPoly A B).eval α)
    · right; right
      refine ⟨?_, h0, hsq⟩
      obtain ⟨y, hy⟩ := hsq
      have hy0 : y ≠ 0 := fun h => h0 (by rw [hy, h, mul_zero])
      have hy_ne : y ≠ -y := by
        intro h
        have h2 : (2 : ZMod p) * y = 0 := by linear_combination h
        rcases mul_eq_zero.mp h2 with h2z | hyz
        · exact two_ne_zero_zmod hp3 h2z
        · exact hy0 hyz
      have hset : Finset.univ.filter (fun z : ZMod p => z ^ 2 = (fPoly A B).eval α) = {y, -y} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hy, ← sq]
        exact sq_eq_sq_iff_eq_or_eq_neg
      rw [hset, Finset.card_pair hy_ne]
    · left
      refine ⟨?_, hsq⟩
      have hset : Finset.univ.filter (fun z : ZMod p => z ^ 2 = (fPoly A B).eval α) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z _ hz
        exact hsq ⟨z, by rw [← sq, hz]⟩
      rw [hset, Finset.card_empty]

private lemma X_pow_p_sub_X_eq_prod :
    (X ^ p - X : (ZMod p)[X]) = ∏ α : ZMod p, (X - C α) := by
  have hmon1 : (X ^ p - X : (ZMod p)[X]).Monic := by
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one p ?_ ?_
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      rw [natDegree_X]; exact hp.out.one_lt.le
    · rw [coeff_sub, coeff_X_pow_self, coeff_X, if_neg (by have := hp.out.one_lt; omega), sub_zero]
  have hmon2 : (∏ α : ZMod p, (X - C α)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun α _ => Polynomial.monic_X_sub_C α
  have hdvd : (∏ α : ZMod p, (X - C α)) ∣ (X ^ p - X : (ZMod p)[X]) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
    · intro α _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_pow, eval_X, ZMod.pow_card, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hdeg1 : (X ^ p - X : (ZMod p)[X]).natDegree = p := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow p
    · rw [natDegree_X, natDegree_X_pow]; exact hp.out.one_lt
  have hdeg2 : (∏ α : ZMod p, (X - C α)).natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun α _ => Polynomial.monic_X_sub_C α]
    simp [ZMod.card]
  have hq0 : q ≠ 0 := fun h => by
    rw [h, mul_zero] at hq
    exact hmon1.ne_zero hq
  have hdegq : q.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hq
    rw [hdeg1, Polynomial.natDegree_mul hmon2.ne_zero hq0, hdeg2] at this
    omega
  have hq1 : q = 1 := by
    have hlc : q.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hq
      rw [hmon1.leadingCoeff, Polynomial.leadingCoeff_mul, hmon2.leadingCoeff, one_mul] at this
      exact this.symm
    have hcoeff : q.coeff 0 = 1 := by
      rw [← hdegq]
      exact hlc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdegq, hcoeff, map_one]
  rw [hq, hq1, mul_one]

private lemma fPoly_deriv_ne_zero_of_root (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {α : ZMod p} (hroot : (fPoly A B).eval α = 0) :
    (Polynomial.derivative (fPoly A B)).eval α ≠ 0 := by
  intro hder
  have h1 : α ^ 3 + A * α + B = 0 := by simpa [fPoly] using hroot
  have h2 : 3 * α ^ 2 + A = 0 := by
    have hd : Polynomial.derivative (fPoly A B) = C 3 * X ^ 2 + C A := by
      simp [fPoly, Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_C_mul]
    simpa [hd] using hder
  apply hΔ
  linear_combination 27 * (B - α ^ 3 - A * α) * h1 +
    (9 * α ^ 4 + 15 * A * α ^ 2 + 4 * A ^ 2) * h2

/-- Root-cancellation calculation: `d(1) = 2p + 1 - N`. -/
private lemma dSeq_one (hp3 : 3 < p) (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    dSeq hp3 A B hΔ 1 = 2 * p + 1 - shortPointCount A B := by
  -- Step 1: Express `x(Q + P)` as `A₁ / B₁` in `RatFunc (ZMod p)`
  have ht_ne : tL A B ^ p ≠ tL A B := by
    intro h
    have hK : tK ^ p = tK :=
      RingHom.injective (algebraMap (RatFunc (ZMod p)) (LField A B)) (by simpa [tL] using h)
    have hP : (X ^ p : (ZMod p)[X]) = X :=
      algebraMap_ratFunc_injective (by simpa [tK, RatFunc.algebraMap_X] using hK)
    have hdeg := congrArg Polynomial.natDegree hP
    rw [natDegree_X_pow, natDegree_X] at hdeg
    omega
  have hR1 : ptR hp3 A B hΔ 1 = ptQ hp3 A B hΔ + ptP hp3 A B hΔ := by
    unfold ptR; rw [one_zsmul]
  unfold dSeq
  rw [hR1]
  unfold ptQ ptP
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne ht_ne]
  let A₁ : (ZMod p)[X] :=
    fPoly A B * (fPoly A B ^ ((p - 1) / 2) - 1) ^ 2 - (X ^ p + X) * (X ^ p - X) ^ 2
  let B₁ : (ZMod p)[X] := (X ^ p - X) ^ 2
  have hXp_ne : (X ^ p - X : (ZMod p)[X]) ≠ 0 := by
    intro h
    have hdeg := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
    rw [natDegree_X_pow, natDegree_X] at hdeg
    omega
  have hB₁0 : B₁ ≠ 0 := pow_ne_zero 2 hXp_ne
  have hx1_eq : algebraMap (RatFunc (ZMod p)) (LField A B)
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A₁ /
       algebraMap (ZMod p)[X] (RatFunc (ZMod p)) B₁) =
      (shortCurveL A B).toAffine.addX (tL A B ^ p) (tL A B)
        ((shortCurveL A B).toAffine.slope (tL A B ^ p) (tL A B) (eta A B ^ p) (eta A B)) := by
    rw [shortCurveL_addX, shortCurveL_slope_of_X_ne A B ht_ne]
    have hodd : 2 * ((p - 1) / 2) + 1 = p := by
      obtain ⟨k, hk⟩ := odd_prime_of_three_lt hp3
      omega
    have hηp : eta A B ^ p = eta A B * (eta A B ^ 2) ^ ((p - 1) / 2) := by
      rw [← pow_mul, ← pow_succ', hodd]
    have hA₁_map : algebraMap (RatFunc (ZMod p)) (LField A B)
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A₁) =
        eta A B ^ 2 * ((eta A B ^ 2) ^ ((p - 1) / 2) - 1) ^ 2 -
        (tL A B ^ p + tL A B) * (tL A B ^ p - tL A B) ^ 2 := by
      simp only [A₁, map_sub, map_add, map_mul, map_pow, map_one, RatFunc.algebraMap_X]
      have hf : algebraMap (RatFunc (ZMod p)) (LField A B)
          (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (fPoly A B)) = eta A B ^ 2 := (eta_sq A B).symm
      rw [hf]
      rfl
    have hB₁_map : algebraMap (RatFunc (ZMod p)) (LField A B)
        (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) B₁) = (tL A B ^ p - tL A B) ^ 2 := by
      simp only [B₁, map_pow, map_sub, RatFunc.algebraMap_X]
      rfl
    rw [map_div₀, hA₁_map, hB₁_map]
    have hsub_ne : tL A B ^ p - tL A B ≠ 0 := sub_ne_zero.mpr ht_ne
    field_simp [hsub_ne]
    rw [hηp]
    ring
  rw [ptDeg_some_of_eq A B hx1_eq]
  -- Step 2: Compute `A₁.natDegree = 2 * p + 1` and `B₁.natDegree = 2 * p`
  have hB₁_deg : B₁.natDegree = 2 * p := by
    dsimp only [B₁]
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · rw [natDegree_X_pow]
    · rw [natDegree_X, natDegree_X_pow]; exact hp.out.one_lt
  have hA₁_deg : A₁.natDegree = 2 * p + 1 := by
    have hodd : 2 * ((p - 1) / 2) + 1 = p := by
      obtain ⟨k, hk⟩ := odd_prime_of_three_lt hp3; omega
    have hfp : fPoly A B ^ p = X ^ (3 * p) + C A * X ^ p + C B := by
      unfold fPoly
      rw [add_pow_char, add_pow_char, mul_pow, ← pow_mul, mul_comm 3 p, ← map_pow, ← map_pow,
        ZMod.pow_card, ZMod.pow_card]
    have hexpand : fPoly A B * (fPoly A B ^ ((p - 1) / 2) - 1) ^ 2 =
        fPoly A B ^ p - C 2 * fPoly A B ^ ((p - 1) / 2 + 1) + fPoly A B := by
      have h1 : fPoly A B * (fPoly A B ^ ((p - 1) / 2)) ^ 2 = fPoly A B ^ p := by
        rw [← pow_mul, mul_comm _ 2, ← pow_succ', hodd]
      have h2 : fPoly A B * fPoly A B ^ ((p - 1) / 2) = fPoly A B ^ ((p - 1) / 2 + 1) := by
        rw [pow_succ']
      calc fPoly A B * (fPoly A B ^ ((p - 1) / 2) - 1) ^ 2
          = fPoly A B * (fPoly A B ^ ((p - 1) / 2)) ^ 2 -
            C 2 * (fPoly A B * fPoly A B ^ ((p - 1) / 2)) + fPoly A B := by
            simp only [map_ofNat]; ring
        _ = fPoly A B ^ p - C 2 * fPoly A B ^ ((p - 1) / 2 + 1) + fPoly A B := by rw [h1, h2]
    have hpoly2 : (X ^ p + X : (ZMod p)[X]) * (X ^ p - X) ^ 2 =
        X ^ (3 * p) - X ^ (2 * p + 1) - X ^ (p + 2) + X ^ 3 := by
      have h3p : (X ^ p : (ZMod p)[X]) ^ 3 = X ^ (3 * p) := by rw [← pow_mul, mul_comm]
      have h2p : (X ^ p : (ZMod p)[X]) ^ 2 * X = X ^ (2 * p + 1) := by
        rw [← pow_mul, mul_comm p 2, ← pow_succ]
      have hp2 : (X ^ p : (ZMod p)[X]) * X ^ 2 = X ^ (p + 2) := by rw [← pow_add]
      linear_combination h3p - h2p - hp2
    have hA₁_rew : A₁ = X ^ (2 * p + 1) +
        (C A * X ^ p + C B - C 2 * fPoly A B ^ ((p - 1) / 2 + 1) + fPoly A B +
          X ^ (p + 2) - X ^ 3) := by
      dsimp only [A₁]
      rw [hexpand, hfp, hpoly2]
      ring
    rw [hA₁_rew, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow (2 * p + 1)
    · rw [natDegree_X_pow]
      have hmid : (C 2 * fPoly A B ^ ((p - 1) / 2 + 1)).natDegree < 2 * p + 1 := by
        refine (Polynomial.natDegree_mul_le).trans_lt ?_
        rw [natDegree_C, zero_add]
        refine (Polynomial.natDegree_pow_le).trans_lt ?_
        rw [natDegree_fPoly]; omega
      have h1 : (C A * X ^ p + C B).natDegree < 2 * p + 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · refine (Polynomial.natDegree_mul_le).trans_lt ?_
          rw [natDegree_C, natDegree_X_pow]; omega
        · rw [natDegree_C]; omega
      have h2 : (fPoly A B).natDegree < 2 * p + 1 := by rw [natDegree_fPoly]; omega
      have h3 : (X ^ (p + 2) : (ZMod p)[X]).natDegree < 2 * p + 1 := by
        rw [natDegree_X_pow]; omega
      have h4 : (X ^ 3 : (ZMod p)[X]).natDegree < 2 * p + 1 := by
        rw [natDegree_X_pow]; omega
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ h4)
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ h3)
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ h2)
      exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt h1 hmid)
  -- Step 3: Factor out `G = ∏ α, (X - C α) ^ fiberCount A B α`
  let G : (ZMod p)[X] := ∏ α : ZMod p, (X - C α) ^ fiberCount A B α
  let B₁' : (ZMod p)[X] := ∏ α : ZMod p, (X - C α) ^ (2 - fiberCount A B α)
  have hG_monic : G.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun α _ => (Polynomial.monic_X_sub_C α).pow _
  have hB₁'_monic : B₁'.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun α _ => (Polynomial.monic_X_sub_C α).pow _
  have hB₁_eq : B₁ = G * B₁' := by
    dsimp only [B₁, G, B₁']
    rw [X_pow_p_sub_X_eq_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α _ => ?_
    rw [← pow_add, Nat.add_sub_of_le (fiberCount_le_two A B α)]
  -- Show `(X - C α) ^ fiberCount A B α ∣ A₁` for every `α`
  have hfactor_dvd : ∀ α : ZMod p, (X - C α) ^ fiberCount A B α ∣ A₁ := by
    intro α
    have hXsub_dvd : (X - C α) ∣ (X ^ p - X) := by
      rw [X_pow_p_sub_X_eq_prod]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ α)
    have hXsub2_dvd : (X - C α) ^ 2 ∣ (X ^ p + X) * (X ^ p - X) ^ 2 :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hXsub_dvd 2) _
    rcases fiberCount_cases hp3 A B α with ⟨hfc, _⟩ | ⟨hfc, h0⟩ | ⟨hfc, hne0, hsq⟩
    · rw [hfc, pow_zero]; exact one_dvd _
    · rw [hfc, pow_one]
      refine dvd_sub ?_ (dvd_trans (dvd_pow_self _ (by decide)) hXsub2_dvd)
      exact dvd_mul_of_dvd_left (Polynomial.dvd_iff_isRoot.mpr h0) _
    · rw [hfc]
      refine dvd_sub ?_ hXsub2_dvd
      have heuler : ((fPoly A B).eval α) ^ ((p - 1) / 2) = 1 := by
        have hchar2 : ringChar (ZMod p) ≠ 2 := by
          rw [ZMod.ringChar_zmod_n]; omega
        have h := (FiniteField.isSquare_iff hchar2 hne0).mp hsq
        have hcard : Fintype.card (ZMod p) / 2 = (p - 1) / 2 := by
          rw [ZMod.card]
          obtain ⟨k, hk⟩ := odd_prime_of_three_lt hp3; omega
        rwa [hcard] at h
      have hd1 : (X - C α) ∣ (fPoly A B ^ ((p - 1) / 2) - 1) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_pow, eval_one, heuler, sub_self]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd1 2) _
  have hG_dvd_A₁ : G ∣ A₁ := by
    refine Finset.prod_dvd_of_coprime ?_ (fun α _ => hfactor_dvd α)
    intro a _ b _ hab
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow
  obtain ⟨A₁', hA₁_eq⟩ := hG_dvd_A₁
  -- Show `IsCoprime A₁' B₁'`
  have hcop : IsCoprime A₁' B₁' := by
    refine IsCoprime.prod_right fun α _ => ?_
    rcases fiberCount_cases hp3 A B α with ⟨hfc, hnsq⟩ | ⟨hfc, h0⟩ | ⟨hfc, _, _⟩
    · rw [hfc]
      refine IsCoprime.pow_right ?_
      refine ((Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd.mpr ?_).symm
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      intro hA₁'0
      have hA₁0 : A₁.eval α = 0 := by
        rw [hA₁_eq, eval_mul, hA₁'0, mul_zero]
      have hne0 : (fPoly A B).eval α ≠ 0 := fun h => hnsq ⟨0, by rw [mul_zero, h]⟩
      have hchar2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
      have hcard : Fintype.card (ZMod p) / 2 = (p - 1) / 2 := by
        rw [ZMod.card]; obtain ⟨k, hk⟩ := odd_prime_of_three_lt hp3; omega
      have heuler : ((fPoly A B).eval α) ^ ((p - 1) / 2) ≠ 1 := by
        intro h1
        apply hnsq
        rw [FiniteField.isSquare_iff hchar2 hne0, hcard]
        exact h1
      have hXp0 : α ^ p - α = 0 := by rw [ZMod.pow_card, sub_self]
      have heval : A₁.eval α = (fPoly A B).eval α * (((fPoly A B).eval α) ^ ((p - 1) / 2) - 1) ^ 2 := by
        simp [A₁, hXp0]
      rw [heval] at hA₁0
      rcases mul_eq_zero.mp hA₁0 with hf0 | hpow0
      · exact hne0 hf0
      · exact heuler (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0))
    · rw [hfc]
      simp only [Nat.reduceSub, pow_one]
      -- Show `¬ (X - C α) ∣ A₁'`, i.e., `¬ (X - C α) ^ 2 ∣ A₁`
      refine ((Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd.mpr ?_).symm
      intro hdvd'
      have hG_split : (X - C α) ∣ G := by
        have hmem := Finset.dvd_prod_of_mem (fun β : ZMod p => (X - C β) ^ fiberCount A B β) (Finset.mem_univ α)
        rwa [hfc, pow_one] at hmem
      have hsq_dvd_A₁ : (X - C α) ^ 2 ∣ A₁ := by
        rw [hA₁_eq, sq]
        exact mul_dvd_mul hG_split hdvd'
      have hXsub_dvd : (X - C α) ∣ (X ^ p - X) := by
        rw [X_pow_p_sub_X_eq_prod]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ α)
      have hXsub2_dvd : (X - C α) ^ 2 ∣ (X ^ p + X) * (X ^ p - X) ^ 2 :=
        dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hXsub_dvd 2) _
      have hsq_dvd_prod : (X - C α) ^ 2 ∣ fPoly A B * (fPoly A B ^ ((p - 1) / 2) - 1) ^ 2 := by
        have hrew : fPoly A B * (fPoly A B ^ ((p - 1) / 2) - 1) ^ 2 =
            A₁ + (X ^ p + X) * (X ^ p - X) ^ 2 := by dsimp only [A₁]; ring
        rw [hrew]
        exact dvd_add hsq_dvd_A₁ hXsub2_dvd
      -- `(X - C α)` is coprime to `(fPoly ^ ((p-1)/2) - 1) ^ 2` since it evaluates to `(-1)^2 = 1 ≠ 0`
      have hcop_rhs : IsCoprime ((X - C α) ^ 2) ((fPoly A B ^ ((p - 1) / 2) - 1) ^ 2) := by
        refine IsCoprime.pow_left (IsCoprime.pow_right ?_)
        refine (Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd.mpr ?_
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_pow, eval_one, h0]
        have hpos : (p - 1) / 2 ≠ 0 := by omega
        rw [zero_pow hpos, zero_sub]
        exact neg_ne_zero.mpr one_ne_zero
      have hsq_dvd_f : (X - C α) ^ 2 ∣ fPoly A B := hcop_rhs.dvd_of_dvd_mul_right hsq_dvd_prod
      -- Contradicts `f'(α) ≠ 0`
      obtain ⟨q, hq⟩ := hsq_dvd_f
      have hder := congrArg Polynomial.derivative hq
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one] at hder
      have hder_eval := congrArg (Polynomial.eval α) hder
      simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
        Nat.add_one_sub_one, pow_one, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
        add_zero] at hder_eval
      exact fPoly_deriv_ne_zero_of_root A B hΔ h0 hder_eval
    · rw [hfc]
      simp only [tsub_self, pow_zero]
      exact isCoprime_one_right
  -- Step 4: Cancel `G` and compute `rdeg (A₁' / B₁') = 2 * p + 1 - N`
  have hG_deg : G.natDegree = shortPointCount A B := by
    rw [shortPointCount_eq_sum_fiber]
    dsimp only [G]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun α _ => (Polynomial.monic_X_sub_C α).pow _]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hG0 : G ≠ 0 := hG_monic.ne_zero
  have hB₁'0 : B₁' ≠ 0 := hB₁'_monic.ne_zero
  have hA₁0 : A₁ ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hA₁_deg; omega
  have hA₁'0 : A₁' ≠ 0 := fun h0 => hA₁0 (by rw [hA₁_eq, h0, mul_zero])
  have hdiv_eq : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A₁ /
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) B₁ =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) A₁' /
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) B₁' := by
    rw [hA₁_eq, hB₁_eq, map_mul, map_mul,
      mul_div_mul_left _ _ (mt (algebraMap_ratFunc_eq_zero_iff G).mp hG0)]
  rw [hdiv_eq, rdeg_div_of_isCoprime A₁' B₁' hB₁'0 hcop]
  have hA₁'_deg : A₁'.natDegree + shortPointCount A B = 2 * p + 1 := by
    have := congrArg Polynomial.natDegree hA₁_eq
    rw [hA₁_deg, Polynomial.natDegree_mul hG0 hA₁'0, hG_deg] at this
    omega
  have hB₁'_deg : B₁'.natDegree + shortPointCount A B = 2 * p := by
    have := congrArg Polynomial.natDegree hB₁_eq
    rw [hB₁_deg, Polynomial.natDegree_mul hG0 hB₁'0, hG_deg] at this
    omega
  omega

/-! ## Section 4: Hasse's Theorem for Short Weierstrass Curves over `ZMod p` -/

private lemma quadratic_upper_of_manin {f : ℤ → ℕ}
    (h : ∀ n : ℤ, f (n + 1) + f (n - 1) ≤ 2 * f n + 2) (n : ℤ) :
    (f n : ℤ) ≤ n ^ 2 + ((f 1 : ℤ) - (f 0 : ℤ) - 1) * n + (f 0 : ℤ) := by
  have hZ : ∀ k : ℤ, (f (k + 1) : ℤ) - (f k : ℤ) ≤ (f k : ℤ) - (f (k - 1) : ℤ) + 2 := by
    intro k; have := h k; omega
  have hpos : ∀ m : ℕ, (f m : ℤ) ≤ (m : ℤ) ^ 2 + ((f 1 : ℤ) - (f 0 : ℤ) - 1) * (m : ℤ) + (f 0 : ℤ) ∧
      (f (m + 1) : ℤ) - (f m : ℤ) ≤ (f 1 : ℤ) - (f 0 : ℤ) + 2 * (m : ℤ) := by
    intro m
    induction m with
    | zero => constructor <;> simp
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hstep := hZ ((k : ℤ) + 1)
      simp only [add_sub_cancel_right] at hstep
      refine ⟨?_, ?_⟩
      · push_cast
        nlinarith [ih1, ih2]
      · push_cast
        linarith [hstep, ih2]
  have hneg : ∀ m : ℕ, (f (-(m : ℤ)) : ℤ) ≤ (-(m : ℤ)) ^ 2 + ((f 1 : ℤ) - (f 0 : ℤ) - 1) * (-(m : ℤ)) + (f 0 : ℤ) ∧
      (f (-(m : ℤ)) : ℤ) - (f (-(m : ℤ) - 1) : ℤ) ≥ (f 1 : ℤ) - (f 0 : ℤ) - 2 * ((m : ℤ) + 1) := by
    intro m
    induction m with
    | zero =>
      have h0 := hZ 0
      simp only [zero_add, zero_sub] at h0
      constructor
      · simp
      · simp only [Nat.cast_zero, neg_zero, zero_sub, ge_iff_le]
        linarith
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hstep := hZ (-(k : ℤ) - 1)
      have hrew1 : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
      have hrew2 : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by push_cast; ring
      rw [hrew1] at hstep
      rw [hrew2]
      refine ⟨?_, ?_⟩
      · nlinarith [ih1, ih2]
      · push_cast
        linarith [hstep, ih2]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact (hpos m).1
  · exact (hneg m).1

/-- **Hasse's Theorem** for a nonsingular short Weierstrass curve over `ZMod p` (`p > 3`):
`(p - N)² ≤ 4 p`. -/
private theorem hasse_short (hp3 : 3 < p) (A B : ZMod p) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ((p : ℤ) - (shortPointCount A B : ℤ)) ^ 2 ≤ 4 * (p : ℤ) := by
  have hquad : ∀ n : ℤ, 0 ≤ n ^ 2 + ((p : ℤ) - (shortPointCount A B : ℤ)) * n + (p : ℤ) := by
    intro n
    have hq := quadratic_upper_of_manin (manin_ineq hp3 A B hΔ) n
    rw [dSeq_zero, dSeq_one] at hq
    have hle : shortPointCount A B ≤ 2 * p := shortPointCount_le_two_mul_p A B
    have hcast : ((2 * p + 1 - shortPointCount A B : ℕ) : ℤ) =
        2 * (p : ℤ) + 1 - (shortPointCount A B : ℤ) := by omega
    rw [hcast] at hq
    have hnn : (0 : ℤ) ≤ (dSeq hp3 A B hΔ n : ℤ) := Int.natCast_nonneg _
    nlinarith
  set a : ℤ := (p : ℤ) - (shortPointCount A B : ℤ)
  rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h1 := hquad (-k)
    rw [hk] at h1 ⊢
    nlinarith
  · have h1 := hquad (-k)
    rw [hk] at h1 ⊢
    -- `0 ≤ k² - (2k + 1)k + p = p - k(k + 1)`, so `k(k + 1) ≤ p`.
    have hle : k * (k + 1) ≤ (p : ℤ) := by nlinarith
    -- Since `k(k + 1)` is even and `p > 3` is odd prime, `k(k + 1) ≠ p`.
    have hne : k * (k + 1) ≠ (p : ℤ) := by
      intro heq
      have heven : Even (k * (k + 1)) := by
        rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m + 1), by ring⟩
        · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
      rw [heq] at heven
      obtain ⟨m, hm⟩ := heven
      have h2p : ((2 : ℕ) : ℤ) ∣ (p : ℤ) := ⟨m, by omega⟩
      have h2p' : 2 ∣ p := Int.ofNat_dvd.mp h2p
      have hp2 : p = 2 := ((Nat.dvd_prime hp.out).mp h2p' |>.resolve_left (by decide)).symm
      omega
    have hlt : k * (k + 1) ≤ (p : ℤ) - 1 := by omega
    nlinarith

end ShortWeierstrass

/-! ## Section 5: Reducing a Rational Elliptic Curve to Short Weierstrass Form mod `p` -/

private lemma ratRed_eq_div {p : ℕ} [Fact p.Prime] (q : ℚ) :
    ModularityConjecture.ratRed q p = (q.num : ZMod p) / (q.den : ZMod p) := by
  simp [ModularityConjecture.ratRed, div_eq_mul_inv]

private lemma ratRed_add {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : ¬ p ∣ q₁.den) (h2 : ¬ p ∣ q₂.den) :
    ModularityConjecture.ratRed (q₁ + q₂) p =
      ModularityConjecture.ratRed q₁ p + ModularityConjecture.ratRed q₂ p := by
  have hd1 : (q₁.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h1
  have hd2 : (q₂.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h2
  have h12 : ¬ p ∣ (q₁ + q₂).den := by
    have hdvd : (q₁ + q₂).den ∣ q₁.den * q₂.den := Rat.add_den_dvd q₁ q₂
    intro h
    rcases (Fact.out : p.Prime).dvd_mul.mp (dvd_trans h hdvd) with h' | h'
    · exact h1 h'
    · exact h2 h'
  have hd12 : ((q₁ + q₂).den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h12
  rw [ratRed_eq_div, ratRed_eq_div, ratRed_eq_div]
  have hrat : ((q₁ + q₂).num : ℚ) * (q₁.den * q₂.den : ℚ) =
      ((q₁.num : ℚ) * q₂.den + (q₂.num : ℚ) * q₁.den) * (q₁ + q₂).den := by
    have h12' : (q₁.num : ℚ) / (q₁.den : ℚ) + (q₂.num : ℚ) / (q₂.den : ℚ) =
        ((q₁ + q₂).num : ℚ) / ((q₁ + q₂).den : ℚ) := by
      rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
    have hq1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
    have hq2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
    have hq12 : ((q₁ + q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ + q₂).den_nz
    field_simp [hq1, hq2, hq12] at h12' ⊢
    linear_combination -h12'
  have hint : (q₁ + q₂).num * ((q₁.den : ℤ) * (q₂.den : ℤ)) =
      (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)) * ((q₁ + q₂).den : ℤ) := by
    exact_mod_cast hrat
  have hmod : ((q₁ + q₂).num : ZMod p) * ((q₁.den : ZMod p) * (q₂.den : ZMod p)) =
      ((q₁.num : ZMod p) * (q₂.den : ZMod p) + (q₂.num : ZMod p) * (q₁.den : ZMod p)) *
      ((q₁ + q₂).den : ZMod p) := by
    have := congrArg (Int.cast (R := ZMod p)) hint
    simpa using this
  field_simp [hd1, hd2, hd12]
  linear_combination hmod

private lemma ratRed_sub {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : ¬ p ∣ q₁.den) (h2 : ¬ p ∣ q₂.den) :
    ModularityConjecture.ratRed (q₁ - q₂) p =
      ModularityConjecture.ratRed q₁ p - ModularityConjecture.ratRed q₂ p := by
  have hneg : ModularityConjecture.ratRed (-q₂) p = -ModularityConjecture.ratRed q₂ p := by
    simp [ModularityConjecture.ratRed]
  rw [sub_eq_add_neg, ratRed_add h1 (by simpa using h2), hneg, sub_eq_add_neg]

private lemma ratRed_mul {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : ¬ p ∣ q₁.den) (h2 : ¬ p ∣ q₂.den) :
    ModularityConjecture.ratRed (q₁ * q₂) p =
      ModularityConjecture.ratRed q₁ p * ModularityConjecture.ratRed q₂ p := by
  have hd1 : (q₁.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h1
  have hd2 : (q₂.den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h2
  have h12 : ¬ p ∣ (q₁ * q₂).den := by
    have hdvd : (q₁ * q₂).den ∣ q₁.den * q₂.den := Rat.mul_den_dvd q₁ q₂
    intro h
    rcases (Fact.out : p.Prime).dvd_mul.mp (dvd_trans h hdvd) with h' | h'
    · exact h1 h'
    · exact h2 h'
  have hd12 : ((q₁ * q₂).den : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h12
  rw [ratRed_eq_div, ratRed_eq_div, ratRed_eq_div]
  have hrat : ((q₁ * q₂).num : ℚ) * ((q₁.den : ℚ) * (q₂.den : ℚ)) =
      ((q₁.num : ℚ) * (q₂.num : ℚ)) * ((q₁ * q₂).den : ℚ) := by
    have h12' : (q₁.num : ℚ) / (q₁.den : ℚ) * ((q₂.num : ℚ) / (q₂.den : ℚ)) =
        ((q₁ * q₂).num : ℚ) / ((q₁ * q₂).den : ℚ) := by
      rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
    have hq1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
    have hq2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
    have hq12 : ((q₁ * q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ * q₂).den_nz
    field_simp [hq1, hq2, hq12] at h12' ⊢
    linear_combination -h12'
  have hint : (q₁ * q₂).num * ((q₁.den : ℤ) * (q₂.den : ℤ)) =
      (q₁.num * q₂.num) * ((q₁ * q₂).den : ℤ) := by
    exact_mod_cast hrat
  have hmod : ((q₁ * q₂).num : ZMod p) * ((q₁.den : ZMod p) * (q₂.den : ZMod p)) =
      ((q₁.num : ZMod p) * (q₂.num : ZMod p)) * ((q₁ * q₂).den : ZMod p) := by
    have := congrArg (Int.cast (R := ZMod p)) hint
    simpa using this
  field_simp [hd1, hd2, hd12]
  linear_combination hmod

private lemma not_dvd_add_den {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : ¬ p ∣ q₁.den) (h2 : ¬ p ∣ q₂.den) : ¬ p ∣ (q₁ + q₂).den := fun h => by
  rcases (Fact.out : p.Prime).dvd_mul.mp (dvd_trans h (Rat.add_den_dvd q₁ q₂)) with h' | h'
  · exact h1 h'
  · exact h2 h'

private lemma not_dvd_sub_den {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : ¬ p ∣ q₁.den) (h2 : ¬ p ∣ q₂.den) : ¬ p ∣ (q₁ - q₂).den := by
  rw [sub_eq_add_neg]; exact not_dvd_add_den h1 (by simpa using h2)

private lemma not_dvd_mul_den {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : ¬ p ∣ q₁.den) (h2 : ¬ p ∣ q₂.den) : ¬ p ∣ (q₁ * q₂).den := fun h => by
  rcases (Fact.out : p.Prime).dvd_mul.mp (dvd_trans h (Rat.mul_den_dvd q₁ q₂)) with h' | h'
  · exact h1 h'
  · exact h2 h'

private lemma not_dvd_pow_den {p : ℕ} [Fact p.Prime] {q : ℚ}
    (h : ¬ p ∣ q.den) (n : ℕ) : ¬ p ∣ (q ^ n).den := by
  induction n with
  | zero => simp [(Fact.out : p.Prime).not_dvd_one]
  | succ k ih => rw [pow_succ]; exact not_dvd_mul_den ih h

private lemma not_dvd_ofNat_den {p : ℕ} (n : ℕ) [n.AtLeastTwo] [Fact p.Prime] :
    ¬ p ∣ ((OfNat.ofNat n : ℚ).den) := by
  simp [(Fact.out : p.Prime).not_dvd_one]

private lemma ratRed_pow {p : ℕ} [Fact p.Prime] {q : ℚ} (h : ¬ p ∣ q.den) (n : ℕ) :
    ModularityConjecture.ratRed (q ^ n) p = (ModularityConjecture.ratRed q p) ^ n := by
  induction n with
  | zero => simp [ModularityConjecture.ratRed]
  | succ k ih =>
    rw [pow_succ, pow_succ, ratRed_mul (not_dvd_pow_den h k) h, ih]

private lemma ratRed_ofNat {p : ℕ} [Fact p.Prime] (n : ℕ) [n.AtLeastTwo] :
    ModularityConjecture.ratRed (OfNat.ofNat n : ℚ) p = (OfNat.ofNat n : ZMod p) := by
  simp [ModularityConjecture.ratRed]

/-- Reducing `E : WeierstrassCurve ℚ` at a prime `p` not dividing any coefficient denominator
preserves the discriminant `Δ`. -/
private lemma ratRed_Δ_eq {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℚ)
    (h1 : ¬ p ∣ E.a₁.den) (h2 : ¬ p ∣ E.a₂.den) (h3 : ¬ p ∣ E.a₃.den)
    (h4 : ¬ p ∣ E.a₄.den) (h6 : ¬ p ∣ E.a₆.den) :
    let Ep : WeierstrassCurve (ZMod p) :=
      ⟨ModularityConjecture.ratRed E.a₁ p, ModularityConjecture.ratRed E.a₂ p,
       ModularityConjecture.ratRed E.a₃ p, ModularityConjecture.ratRed E.a₄ p,
       ModularityConjecture.ratRed E.a₆ p⟩
    ModularityConjecture.ratRed E.Δ p = Ep.Δ := by
  intro Ep
  have hb2_den : ¬ p ∣ E.b₂.den := by
    dsimp [WeierstrassCurve.b₂]
    exact not_dvd_add_den (not_dvd_pow_den h1 2) (not_dvd_mul_den (not_dvd_ofNat_den 4) h2)
  have hb4_den : ¬ p ∣ E.b₄.den := by
    dsimp [WeierstrassCurve.b₄]
    exact not_dvd_add_den (not_dvd_mul_den (not_dvd_ofNat_den 2) h4) (not_dvd_mul_den h1 h3)
  have hb6_den : ¬ p ∣ E.b₆.den := by
    dsimp [WeierstrassCurve.b₆]
    exact not_dvd_add_den (not_dvd_pow_den h3 2) (not_dvd_mul_den (not_dvd_ofNat_den 4) h6)
  have hb8_den : ¬ p ∣ E.b₈.den := by
    dsimp [WeierstrassCurve.b₈]
    refine not_dvd_sub_den (not_dvd_add_den (not_dvd_sub_den (not_dvd_add_den ?_ ?_) ?_) ?_) ?_
    · exact not_dvd_mul_den (not_dvd_pow_den h1 2) h6
    · exact not_dvd_mul_den (not_dvd_mul_den (not_dvd_ofNat_den 4) h2) h6
    · exact not_dvd_mul_den (not_dvd_mul_den h1 h3) h4
    · exact not_dvd_mul_den h2 (not_dvd_pow_den h3 2)
    · exact not_dvd_pow_den h4 2
  have hb2 : ModularityConjecture.ratRed E.b₂ p = Ep.b₂ := by
    dsimp [WeierstrassCurve.b₂, Ep]
    rw [ratRed_add (not_dvd_pow_den h1 2) (not_dvd_mul_den (not_dvd_ofNat_den 4) h2),
      ratRed_pow h1 2, ratRed_mul (not_dvd_ofNat_den 4) h2, ratRed_ofNat]
  have hb4 : ModularityConjecture.ratRed E.b₄ p = Ep.b₄ := by
    dsimp [WeierstrassCurve.b₄, Ep]
    rw [ratRed_add (not_dvd_mul_den (not_dvd_ofNat_den 2) h4) (not_dvd_mul_den h1 h3),
      ratRed_mul (not_dvd_ofNat_den 2) h4, ratRed_mul h1 h3, ratRed_ofNat]
  have hb6 : ModularityConjecture.ratRed E.b₆ p = Ep.b₆ := by
    dsimp [WeierstrassCurve.b₆, Ep]
    rw [ratRed_add (not_dvd_pow_den h3 2) (not_dvd_mul_den (not_dvd_ofNat_den 4) h6),
      ratRed_pow h3 2, ratRed_mul (not_dvd_ofNat_den 4) h6, ratRed_ofNat]
  have hb8 : ModularityConjecture.ratRed E.b₈ p = Ep.b₈ := by
    dsimp [WeierstrassCurve.b₈, Ep]
    rw [ratRed_sub (not_dvd_add_den (not_dvd_sub_den (not_dvd_add_den
          (not_dvd_mul_den (not_dvd_pow_den h1 2) h6)
          (not_dvd_mul_den (not_dvd_mul_den (not_dvd_ofNat_den 4) h2) h6))
          (not_dvd_mul_den (not_dvd_mul_den h1 h3) h4))
          (not_dvd_mul_den h2 (not_dvd_pow_den h3 2))) (not_dvd_pow_den h4 2),
      ratRed_add (not_dvd_sub_den (not_dvd_add_den
          (not_dvd_mul_den (not_dvd_pow_den h1 2) h6)
          (not_dvd_mul_den (not_dvd_mul_den (not_dvd_ofNat_den 4) h2) h6))
          (not_dvd_mul_den (not_dvd_mul_den h1 h3) h4))
          (not_dvd_mul_den h2 (not_dvd_pow_den h3 2)),
      ratRed_sub (not_dvd_add_den
          (not_dvd_mul_den (not_dvd_pow_den h1 2) h6)
          (not_dvd_mul_den (not_dvd_mul_den (not_dvd_ofNat_den 4) h2) h6))
          (not_dvd_mul_den (not_dvd_mul_den h1 h3) h4),
      ratRed_add (not_dvd_mul_den (not_dvd_pow_den h1 2) h6)
          (not_dvd_mul_den (not_dvd_mul_den (not_dvd_ofNat_den 4) h2) h6),
      ratRed_mul (not_dvd_pow_den h1 2) h6, ratRed_pow h1 2,
      ratRed_mul (not_dvd_mul_den (not_dvd_ofNat_den 4) h2) h6,
      ratRed_mul (not_dvd_ofNat_den 4) h2, ratRed_ofNat,
      ratRed_mul (not_dvd_mul_den h1 h3) h4, ratRed_mul h1 h3,
      ratRed_mul h2 (not_dvd_pow_den h3 2), ratRed_pow h3 2,
      ratRed_pow h4 2]
  dsimp [WeierstrassCurve.Δ]
  have t1 : ¬ p ∣ (-E.b₂ ^ 2 * E.b₈).den := by
    have hnegb : ¬ p ∣ (-E.b₂ ^ 2).den := by rw [Rat.neg_den]; exact not_dvd_pow_den hb2_den 2
    exact not_dvd_mul_den hnegb hb8_den
  have t2 : ¬ p ∣ (8 * E.b₄ ^ 3).den := not_dvd_mul_den (not_dvd_ofNat_den 8) (not_dvd_pow_den hb4_den 3)
  have t3 : ¬ p ∣ (27 * E.b₆ ^ 2).den := not_dvd_mul_den (not_dvd_ofNat_den 27) (not_dvd_pow_den hb6_den 2)
  have t4 : ¬ p ∣ (9 * E.b₂ * E.b₄ * E.b₆).den :=
    not_dvd_mul_den (not_dvd_mul_den (not_dvd_mul_den (not_dvd_ofNat_den 9) hb2_den) hb4_den) hb6_den
  rw [ratRed_add (not_dvd_sub_den (not_dvd_sub_den t1 t2) t3) t4,
    ratRed_sub (not_dvd_sub_den t1 t2) t3, ratRed_sub t1 t2]
  have hneg : ModularityConjecture.ratRed (-E.b₂ ^ 2) p =
      -ModularityConjecture.ratRed (E.b₂ ^ 2) p := by simp [ModularityConjecture.ratRed]
  have hnegb : ¬ p ∣ (-E.b₂ ^ 2).den := by rw [Rat.neg_den]; exact not_dvd_pow_den hb2_den 2
  rw [ratRed_mul hnegb hb8_den, hneg, ratRed_pow hb2_den 2,
    ratRed_mul (not_dvd_ofNat_den 8) (not_dvd_pow_den hb4_den 3), ratRed_ofNat, ratRed_pow hb4_den 3,
    ratRed_mul (not_dvd_ofNat_den 27) (not_dvd_pow_den hb6_den 2), ratRed_ofNat, ratRed_pow hb6_den 2,
    ratRed_mul (not_dvd_mul_den (not_dvd_mul_den (not_dvd_ofNat_den 9) hb2_den) hb4_den) hb6_den,
    ratRed_mul (not_dvd_mul_den (not_dvd_ofNat_den 9) hb2_den) hb4_den,
    ratRed_mul (not_dvd_ofNat_den 9) hb2_den, ratRed_ofNat,
    hb2, hb4, hb6, hb8]

/-- Completing the square and cube on a Weierstrass curve over `ZMod p` (`p > 3`) preserves
the number of affine `𝔽_p`-points and produces a nonsingular short Weierstrass curve. -/
private lemma card_general_eq_short {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p)
    (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0) :
    ∃ (A B : ZMod p), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      (Finset.univ.filter (fun P : ZMod p × ZMod p =>
        P.2 ^ 2 + W.a₁ * P.1 * P.2 + W.a₃ * P.2 =
          P.1 ^ 3 + W.a₂ * P.1 ^ 2 + W.a₄ * P.1 + W.a₆)).card =
      shortPointCount A B := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp3
  have h3 : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp3
  have h12 : (12 : ZMod p) ≠ 0 := by
    have : (12 : ZMod p) = 2 ^ 2 * 3 := by ring
    rw [this]; exact mul_ne_zero (pow_ne_zero 2 h2) h3
  have h16 : (16 : ZMod p) ≠ 0 := by
    have : (16 : ZMod p) = 2 ^ 4 := by ring
    rw [this]; exact pow_ne_zero 4 h2
  have h48 : (48 : ZMod p) ≠ 0 := by
    have : (48 : ZMod p) = 2 ^ 4 * 3 := by ring
    rw [this]; exact mul_ne_zero (pow_ne_zero 4 h2) h3
  have h864 : (864 : ZMod p) ≠ 0 := by
    have : (864 : ZMod p) = 2 ^ 5 * 3 ^ 3 := by ring
    rw [this]; exact mul_ne_zero (pow_ne_zero 5 h2) (pow_ne_zero 3 h3)
  let A : ZMod p := -W.c₄ / 48
  let B : ZMod p := -W.c₆ / 864
  refine ⟨A, B, ?_, ?_⟩
  · -- `4 * A ^ 3 + 27 * B ^ 2 = -W.Δ / 16 ≠ 0`
    have hdisc : 4 * A ^ 3 + 27 * B ^ 2 = -W.Δ / 16 := by
      dsimp only [A, B, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      field_simp [h48, h864, h16]
      ring
    rw [hdisc]
    exact div_ne_zero (neg_ne_zero.mpr hΔ) h16
  · -- Explicit bijection `(x, y) ↦ (x + b₂/12, y + (a₁*x + a₃)/2)`
    unfold shortPointCount
    refine Finset.card_bij
      (fun P _ => (P.1 + W.b₂ / 12, P.2 + (W.a₁ * P.1 + W.a₃) / 2)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fPoly, eval_add, eval_pow,
        eval_mul, eval_C, eval_X] at hmem ⊢
      have hiden : (y + (W.a₁ * x + W.a₃) / 2) ^ 2 -
          ((x + W.b₂ / 12) ^ 3 + A * (x + W.b₂ / 12) + B) =
          (y ^ 2 + W.a₁ * x * y + W.a₃ * y) -
          (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
        dsimp only [A, B, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
          WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
        field_simp [h2, h12, h48, h864]
        ring
      rw [← sub_eq_zero, hiden, sub_eq_zero]
      exact hmem
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      have hx : x₁ = x₂ := add_right_cancel heq.1
      subst hx
      have hy : y₁ = y₂ := add_right_cancel heq.2
      subst hy; rfl
    · intro ⟨u, v⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fPoly, eval_add, eval_pow,
        eval_mul, eval_C, eval_X] at hmem
      let x := u - W.b₂ / 12
      let y := v - (W.a₁ * x + W.a₃) / 2
      refine ⟨(x, y), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hiden : (y ^ 2 + W.a₁ * x * y + W.a₃ * y) -
            (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) =
            v ^ 2 - (u ^ 3 + A * u + B) := by
          dsimp only [x, y, A, B, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
            WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
          field_simp [h2, h12, h48, h864]
          ring
        rw [← sub_eq_zero, hiden, sub_eq_zero]
        exact hmem
      · simp [x, y]

end HasseManin

theorem OMA.solution : OMA.R_SatoTateConjecture_satoTate_conjecture_R1_H1_R1.H1 := by
  intro E hEll
  have hΔ_ne : E.Δ ≠ 0 := hEll.1.ne_zero
  -- Choose threshold `M` strictly above `3`, all coefficient denominators, and `|E.Δ.num|, E.Δ.den`
  let M : ℕ := max 3 (max E.a₁.den (max E.a₂.den (max E.a₃.den
    (max E.a₄.den (max E.a₆.den (max E.Δ.num.natAbs E.Δ.den)))))) + 1
  filter_upwards [Filter.eventually_ge_atTop M] with p hpM hp_prime
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hp3 : 3 < p := by omega
  have hnot_dvd : ∀ n : ℕ, 0 < n → n < p → ¬ p ∣ n := fun n hn hlt hdvd =>
    absurd (Nat.le_of_dvd hn hdvd) (by omega)
  have h1 : ¬ p ∣ E.a₁.den := hnot_dvd _ E.a₁.pos (by omega)
  have h2 : ¬ p ∣ E.a₂.den := hnot_dvd _ E.a₂.pos (by omega)
  have h3 : ¬ p ∣ E.a₃.den := hnot_dvd _ E.a₃.pos (by omega)
  have h4 : ¬ p ∣ E.a₄.den := hnot_dvd _ E.a₄.pos (by omega)
  have h6 : ¬ p ∣ E.a₆.den := hnot_dvd _ E.a₆.pos (by omega)
  have hΔnum : ¬ p ∣ E.Δ.num.natAbs :=
    hnot_dvd _ (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hΔ_ne)) (by omega)
  have hΔden : ¬ p ∣ E.Δ.den := hnot_dvd _ E.Δ.pos (by omega)
  let Ep : WeierstrassCurve (ZMod p) :=
    ⟨ModularityConjecture.ratRed E.a₁ p, ModularityConjecture.ratRed E.a₂ p,
     ModularityConjecture.ratRed E.a₃ p, ModularityConjecture.ratRed E.a₄ p,
     ModularityConjecture.ratRed E.a₆ p⟩
  have hEpΔ : Ep.Δ ≠ 0 := by
    rw [← HasseManin.ratRed_Δ_eq E h1 h2 h3 h4 h6, HasseManin.ratRed_eq_div]
    refine div_ne_zero ?_ (mt (ZMod.natCast_eq_zero_iff _ _).mp hΔden)
    intro h0
    have hdvdZ : (p : ℤ) ∣ E.Δ.num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    exact hΔnum (Int.ofNat_dvd_left.mp hdvdZ)
  obtain ⟨A, B, hABΔ, hcard⟩ := HasseManin.card_general_eq_short hp3 Ep hEpΔ
  have hhasse : ((p : ℤ) - (HasseManin.shortPointCount A B : ℤ)) ^ 2 ≤ 4 * (p : ℤ) :=
    HasseManin.hasse_short hp3 A B hABΔ
  -- Identify `Cardinal.toNat (Cardinal.mk (setOfPointsModN E p))` with `shortPointCount A B`
  have hmk : Cardinal.toNat (Cardinal.mk (ModularityConjecture.setOfPointsModN E p)) =
      HasseManin.shortPointCount A B := by
    letI : Fintype (ModularityConjecture.setOfPointsModN E p) :=
      ModularityConjecture.apFintype E ⟨p, by omega⟩
    rw [Cardinal.mk_fintype, Cardinal.toNat_natCast, ← hcard]
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun P => ?_)
    simp [ModularityConjecture.setOfPointsModN, Ep]
  -- Deduce `|normalisedAp E p| ≤ 1`
  unfold SatoTateConjecture.normalisedAp ModularityConjecture.WeierstrassCurve.ap
  rw [hmk]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hden_pos : (0 : ℝ) < 2 * Real.sqrt (p : ℝ) := by positivity
  rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
  have hsq : (((p : ℤ) - (HasseManin.shortPointCount A B : ℤ) : ℤ) : ℝ) ^ 2 ≤
      (2 * Real.sqrt (p : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hp_pos.le]
    have hR : (((p : ℤ) - (HasseManin.shortPointCount A B : ℤ) : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by
      exact_mod_cast hhasse
    linarith
  nlinarith [sq_abs (((p : ℤ) - (HasseManin.shortPointCount A B : ℤ) : ℤ) : ℝ), hden_pos]


import BSDShortTwistCoefficients

/-! Fourier coefficients for integral short models at two and at odd good primes. -/
namespace BSDShortFourierCoefficients
open WeierstrassCurve BSDRankZeroIsogenyClass BSDShortCubicIntegers

/-- The even coefficients vanish whenever the cubic discriminant is odd. -/
theorem even_zero (A B : ℤ) (odd : Odd (delta A B)) {n : ℕ} (hn : 2 ∣ n) :
    (short A B).LFunction n = 0 := by
  let W : WeierstrassCurve ℤ := ⟨0,0,0,A,B⟩
  have disc : W.Δ = 16 * delta A B := by
    simp [W, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, delta]; ring
  have c4 : W.c₄ = -48*A := by simp [W, WeierstrassCurve.c₄, b₂, b₄]; ring
  obtain ⟨u, hu⟩ := odd
  have two (j : ℕ) : (short A B).LFunction (2^(j+1)) = 0 := by
    have h := OMACM8.cm8P2b_LFunction_two_pow_of_minimal W
    apply h
    · rw [disc,hu]; omega
    · rw [disc]; exact dvd_mul_of_dvd_left (by decide) _
    · rw [c4]; exact dvd_mul_of_dvd_left (by decide) _
    · left; rw [disc,hu]; norm_num; omega
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 2 (by decide)
  cases k with
  | zero => exact (hm (by simpa using hn)).elim
  | succ j =>
    have hc := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm
    rw [(OMAHecke.isMultiplicative_LFunction _).map_mul_of_coprime (hc.pow_left _), two, zero_mul]

/-- An executable good-prime trace obtained by counting affine solutions. -/
def trace (A B : ℤ) (p : ℕ) [NeZero p] : ℤ :=
  p - ∑ x : ZMod p, ∑ y : ZMod p, if y^2 = x^3+A*x+B then (1:ℤ) else 0

theorem good_trace (A B : ℤ) [(short A B).IsElliptic] (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (hd : (delta A B : ZMod p) ≠ 0) :
    (short A B).LFunction p = trace A B p := by
  rw [(BSDShortTwistCoefficients.prime_data A B p hp hd).1]
  unfold trace
  simp_rw [OMACM2.cm2C_sum_ite_sq_eq (OMACM2.cm2C_ringChar_ne_two p hp)]
  rw [Finset.sum_add_distrib]; simp [ZMod.card]

/-- The first eight coefficients in order, starting at index one. -/
def Prefix (A B t₃ t₅ t₇ : ℤ) : Prop :=
  ∀ i : Fin 8, (short A B).LFunction (i.val+1) = ![1,0,t₃,0,t₅,0,t₇,0] i

private theorem prefix_of_traces (A B : ℤ) (odd : Odd (delta A B))
    (h₃ : (delta A B : ZMod 3) ≠ 0) (h₅ : (delta A B : ZMod 5) ≠ 0)
    (h₇ : (delta A B : ZMod 7) ≠ 0) :
    Prefix A B (trace A B 3) (trace A B 5) (trace A B 7) := by
  have nz : delta A B ≠ 0 := fun h ↦ h₃ (by rw [h]; simp)
  let : (short A B).IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero]
    have eq : (short A B).Δ = 16*(delta A B:ℚ) := by
      simp [short, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, delta]; ring
    rw [eq]; exact mul_ne_zero (by norm_num) (by exact_mod_cast nz)
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro i; fin_cases i
  · exact (OMAHecke.isMultiplicative_LFunction _).map_one
  · exact even_zero _ _ odd (by decide)
  · exact good_trace _ _ 3 (by decide) h₃
  · exact even_zero _ _ odd (by decide)
  · exact good_trace _ _ 5 (by decide) h₅
  · exact even_zero _ _ odd (by decide)
  · exact good_trace _ _ 7 (by decide) h₇
  · exact even_zero _ _ odd (by decide)

theorem prefix_m1 : Prefix (-1) 1 (-3) (-2) (-4) ∧ Prefix (-1) (-1) 3 (-2) 4 := by
  constructor
  · have h := prefix_of_traces (-1) 1 ⟨-12, by decide⟩ (by decide) (by decide) (by decide)
    convert h using 1 <;> decide
  · have h := prefix_of_traces (-1) (-1) ⟨-12, by decide⟩ (by decide) (by decide) (by decide)
    convert h using 1 <;> decide

theorem prefix_m17 : Prefix (-17) 27 0 1 (-3) ∧ Prefix (-17) (-27) 0 1 3 := by
  constructor
  · have h := prefix_of_traces (-17) 27 ⟨-16, by decide⟩ (by decide) (by decide) (by decide)
    convert h using 1 <;> decide
  · have h := prefix_of_traces (-17) (-27) ⟨-16, by decide⟩ (by decide) (by decide) (by decide)
    convert h using 1 <;> decide

theorem prefix_m55 : Prefix (-55) 157 (-3) 0 2 ∧ Prefix (-55) (-157) 3 0 (-2) := by
  constructor
  · have h := prefix_of_traces (-55) 157 ⟨-12, by decide⟩ (by decide) (by decide) (by decide)
    convert h using 1 <;> decide
  · have h := prefix_of_traces (-55) (-157) ⟨-12, by decide⟩ (by decide) (by decide) (by decide)
    convert h using 1 <;> decide

end BSDShortFourierCoefficients

import BSDGoodTraces

/-! Uniform coefficient estimates for rational elliptic Hasse–Weil series. -/
namespace BSDHasseCoefficients
open WeierstrassCurve NumberField IsDedekindDomain
open scoped Finset

theorem divisor_bound (n : ℕ) : n.divisors.card ≤ 2 * n.sqrt := by
  let S := Finset.Icc 1 n.sqrt
  have sub : n.divisors ⊆ S ∪ S.image (n / ·) := by
    intro d hd
    obtain ⟨dv, hn⟩ := Nat.mem_divisors.mp hd
    obtain ⟨e,he⟩ := dv
    have pos : 0 < d ∧ 0 < e := by
      have : d * e ≠ 0 := he ▸ hn
      simp_all [Nat.pos_iff_ne_zero]
    rcases Nat.le_sqrt_of_eq_mul he with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨pos.1,h⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨e,Finset.mem_Icc.mpr ⟨pos.2,h⟩,by rw [he,Nat.mul_div_cancel _ pos.2]⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ S.card + (S.image (n / ·)).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = _ := by simp [S,two_mul]

theorem hasse (E : WeierstrassCurve ℚ) (n : ℕ) :
    |(E.LFunction n : ℝ)| ≤ (n.divisors.card : ℝ) * Real.sqrt n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [(OMAHecke.isMultiplicative_LFunction _).map_one]
  | prime_pow p k hp hk =>
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (⟨p,hp⟩ : Nat.Primes)
    let : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
      Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := ℚ)).toEquiv
    have h := BSDResearch.local_coefficient_hasse (R := v.adicCompletionIntegers ℚ)
      (E.baseChange (v.adicCompletion ℚ)) k
    have q : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = p := by
      rw [OMAHecke.card_residueField]
      exact congrArg (fun t : Nat.Primes ↦ t.val)
        (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply (⟨p,hp⟩ : Nat.Primes))
    rw [q] at h
    rw [OMACM2.cm2F_LFunction_prime_pow E ⟨p,hp⟩ k]
    have root (j : ℕ) : Real.sqrt ((p:ℝ)^j) = (Real.sqrt p)^j := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
    simpa [v,Nat.divisors_prime_pow hp,root] using h
  | coprime a b ha hb hab ia ib =>
    rw [(OMAHecke.isMultiplicative_LFunction _).map_mul_of_coprime hab,Int.cast_mul,abs_mul,
      hab.card_divisors_mul,Nat.cast_mul,Nat.cast_mul,Real.sqrt_mul (by positivity)]
    calc
      _ ≤ _ := mul_le_mul ia ib (abs_nonneg _) (by positivity)
      _ = _ := by ring

theorem linear (E : WeierstrassCurve ℚ) (n : ℕ) : |E.LFunction n| ≤ 2 * (n : ℤ) := by
  have d : (n.divisors.card : ℝ) ≤ 2 * (n.sqrt : ℝ) := by exact_mod_cast divisor_bound n
  have hnat := Nat.sqrt_le' n
  have hreal : (n.sqrt : ℝ)^2 ≤ n := by exact_mod_cast hnat
  have hs : (n.sqrt : ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by positivity) (by positivity)).mpr hreal
  have h := (hasse E n).trans (mul_le_mul_of_nonneg_right
    (d.trans (mul_le_mul_of_nonneg_left hs (by positivity))) (Real.sqrt_nonneg _))
  rw [mul_assoc,Real.mul_self_sqrt (by positivity)] at h
  exact_mod_cast h

end BSDHasseCoefficients

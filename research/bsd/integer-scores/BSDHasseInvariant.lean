import BSDHasseCoefficients
import BSDShortTwistCoefficients

/-! Recover good-prime elliptic traces from a single polynomial coefficient modulo p. -/
namespace BSDHasseInvariant
open WeierstrassCurve BSDRankZeroIsogenyClass BSDShortCubicIntegers Polynomial
open scoped Polynomial

private theorem power_sum (p i : ℕ) [Fact p.Prime] (hi : i < 2*(p-1)) :
    (∑ x : ZMod p, x^i) = if i=p-1 then -1 else 0 := by
  have hp := (Fact.out : Nat.Prime p).two_le
  by_cases z : i=0
  · subst i; simp [show 0≠p-1 by omega,ZMod.card]
  have iu : (∑ x : ZMod p, x^i) = ∑ x : (ZMod p)ˣ, (x^i:ZMod p) := by
    let e : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
    have eq : Finset.univ.map e = Finset.univ \ {(0:ZMod p)} := by
      ext x
      simpa only [Finset.mem_map,Finset.mem_univ,Function.Embedding.coeFn_mk,true_and,Finset.mem_sdiff,
        Finset.mem_singleton,e] using! isUnit_iff_ne_zero
    rw [← Finset.sum_sdiff ({0} : Finset (ZMod p)).subset_univ,Finset.sum_singleton,zero_pow z,add_zero,←eq,Finset.sum_map]; rfl
  rw [iu,FiniteField.sum_pow_units,ZMod.card]
  congr 1
  apply propext
  constructor
  · rintro ⟨k,hk⟩
    have kn : k=1 := by
      rcases k with _|_|k
      · simp_all
      · rfl
      · have le : 2*(p-1)≤(p-1)*(k+2) := by nlinarith [Nat.zero_le ((p-1)*k)]
        exact False.elim (hi.not_ge (hk ▸ le))
    simp_all
  · rintro rfl; exact dvd_rfl

theorem sum_eval (p : ℕ) [Fact p.Prime] (P : (ZMod p)[X]) (hd : P.natDegree < 2*(p-1)) :
    -(∑ x : ZMod p, P.eval x) = P.coeff (p-1) := by
  have hp := (Fact.out : Nat.Prime p).two_le
  have val (x : ZMod p) : P.eval x=∑ i ∈ Finset.range (2*(p-1)), P.coeff i*x^i := by
    simpa only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C] using congrArg (Polynomial.eval x) (P.as_sum_range_C_mul_X_pow' hd)
  simp_rw [val]
  rw [Finset.sum_comm]; simp_rw [←Finset.mul_sum]
  have eq : (∑ i ∈ Finset.range (2*(p-1)), P.coeff i * ∑ x : ZMod p, x^i) =
      ∑ i ∈ Finset.range (2*(p-1)), if i=p-1 then -P.coeff (p-1) else 0 := by
    apply Finset.sum_congr rfl; intro i hi; rw [power_sum p i (Finset.mem_range.mp hi)]
    split_ifs with h <;> simp [*]
  rw [eq]; simp [Finset.mem_range,show p-1<2*(p-1) by omega]

noncomputable def polynomial (A B : ℤ) (p : ℕ) : (ZMod p)[X] := X^3 + C (A:ZMod p)*X + C (B:ZMod p)

theorem trace_mod (A B : ℤ) [(short A B).IsElliptic] (p : ℕ) [Fact p.Prime] (h2 : p≠2)
    (hd : (delta A B:ZMod p)≠0) :
    ((short A B).LFunction p : ZMod p) = ((polynomial A B p)^(p/2)).coeff (p-1) := by
  have deg : (polynomial A B p).natDegree ≤ 3 := by unfold polynomial; compute_degree
  have hd' : ((polynomial A B p)^(p/2)).natDegree < 2*(p-1) := by
    apply lt_of_le_of_lt (natDegree_pow_le.trans (Nat.mul_le_mul_left _ deg))
    have hp := (Fact.out : Nat.Prime p).two_le
    have odd := (Fact.out : p.Prime).odd_of_ne_two h2
    obtain ⟨k,h⟩ := odd; omega
  rw [←sum_eval _ _ hd',(BSDShortTwistCoefficients.prime_data A B p h2 hd).1]
  push_cast; congr 1; apply Finset.sum_congr rfl; intro x _
  rw [quadraticChar_eq_pow_of_char_ne_two' (OMACM2.cm2C_ringChar_ne_two p h2),ZMod.card]; simp [polynomial]

/-- At p greater than 16 the Hasse interval lies strictly inside the centered residue interval. -/
theorem recover (A B : ℤ) [(short A B).IsElliptic] (p : ℕ) [Fact p.Prime] (hp : 16<p)
    (hd : (delta A B:ZMod p)≠0) :
    (short A B).LFunction p = (((polynomial A B p)^(p/2)).coeff (p-1)).valMinAbs := by
  let a := (short A B).LFunction p
  let z := ((polynomial A B p)^(p/2)).coeff (p-1)
  have res : (a:ZMod p)=z := trace_mod A B p (by omega) hd
  have dv : (p:ℤ) ∣ a-z.valMinAbs := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [res]; simp
  have c : p.divisors.card = 2 := by simp [(Fact.out : p.Prime).divisors,(Fact.out : p.Prime).ne_one.symm]
  have h := BSDHasseCoefficients.hasse (short A B) p
  change |(a:ℝ)| ≤ _ at h
  rw [c] at h; norm_num only [Nat.cast_ofNat] at h
  have ss := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤16) (by exact_mod_cast hp : (16:ℝ)<p)
  rw [show Real.sqrt 16 = 4 by norm_num] at ss
  have hlt : 2*|(a:ℝ)| < p := by
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤p by positivity),mul_pos (sub_pos.mpr ss) (Real.sqrt_pos.mpr (show (0:ℝ)<p by positivity))]
  have hi : 2*|a| < (p:ℤ) := by exact_mod_cast hlt
  obtain ⟨m,hm⟩ := dv
  have ⟨l,u⟩ := z.valMinAbs_mem_Ioc
  change -(p:ℤ) < z.valMinAbs*2 at l
  change z.valMinAbs*2 ≤ (p:ℤ) at u
  have h1 := le_abs_self a
  have h2 := neg_le_abs a
  have hm0 : m=0 := by
    rcases lt_trichotomy m 0 with h|h|h
    · have e : (p:ℤ)*m ≤ -p := by nlinarith [mul_nonneg (show (0:ℤ)≤p by positivity) (show 0≤ -1-m by omega)]
      omega
    · exact h
    · have e := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) (show (0:ℤ)≤p by positivity)
      omega
  change a=z.valMinAbs; rw [hm0,mul_zero] at hm; omega

end BSDHasseInvariant

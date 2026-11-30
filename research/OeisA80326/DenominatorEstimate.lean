import FormalConjectures.OEIS.«80326»
import Mathlib.NumberTheory.Chebyshev

/-! Prime cancellation in the denominator of the Möbius sum A080326. -/
namespace MobiusDenominator
open Finset ArithmeticFunction OeisA80326
def S (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, term k
def r (k : ℕ) : ℚ := if moebius k = 1 then (k:ℚ)⁻¹ else 0
def R (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, r k

private theorem nextSum (f : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ Icc 1 (n+1), f k) = (∑ k ∈ Icc 1 n, f k) + f (n+1) := by
  have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by ext; simp; omega
  rw [h,sum_insert (by simp),add_comm]

theorem denominator_dvd (n : ℕ) : a n ∣ primorial n := by
  change (∑ k ∈ Icc 1 n, term k).den ∣ primorial n
  have aux (s : Finset ℕ) (h : ∀ k ∈ s, 0 < k ∧ k ≤ n) :
      (∑ k ∈ s, term k).den ∣ primorial n := by
    induction s using Finset.induction with
    | empty => simp
    | insert k s hk ih =>
      obtain ⟨pos,le⟩ := h k (mem_insert_self ..)
      rw [sum_insert hk]
      apply (Rat.add_den_dvd_lcm ..).trans
      apply Nat.lcm_dvd _ (ih (fun j hj => h j (mem_insert_of_mem hj)))
      simp only [term]
      split_ifs with hm hz
      · simp
      · simp
      · rw [one_div,Rat.inv_natCast_den_of_pos pos]
        exact (moebius_ne_zero_iff_squarefree.mp hz).dvd_primorial.trans (primorial_dvd_primorial le)
  exact aux _ (by intro k hk; exact mem_Icc.mp hk)

private theorem sub_good {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬p ∣ x.den) (hy : ¬p ∣ y.den) : ¬p ∣ (x-y).den :=
  fun h => (hp.dvd_mul.mp (h.trans (Rat.sub_den_dvd ..))).elim hx hy

private theorem add_good {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬p ∣ x.den) (hy : ¬p ∣ y.den) : ¬p ∣ (x+y).den :=
  fun h => (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd ..))).elim hx hy

theorem correction {p n : ℕ} (hp : p.Prime) (small : n/p<p) :
    ¬ p ∣ (S n - R (n/p) / p).den := by
  induction n with
  | zero => simpa [S,R,Nat.zero_div] using hp.not_dvd_one
  | succ n ih =>
    have old := ih ((Nat.div_le_div_right (Nat.le_succ n)).trans_lt small)
    rw [S, nextSum]
    change ¬p ∣ (S n + term (n+1) - R ((n+1)/p) / p).den
    by_cases hd : p ∣ n+1
    · let j := (n+1)/p
      have he : j = n/p+1 := Nat.succ_div_of_dvd hd
      have eq : p*j = n+1 := Nat.mul_div_cancel' hd
      have hj : 0 < j := he ▸ Nat.zero_lt_succ _
      have cop := hp.coprime_iff_not_dvd.mpr (fun d => (not_lt_of_ge (Nat.le_of_dvd hj d)) small)
      have mu := isMultiplicative_moebius.map_mul_of_coprime cop
      rw [eq,moebius_apply_prime hp] at mu
      have hjq : (j:ℚ) ≠ 0 := by positivity
      have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have eqQ : (n:ℚ)+1 = p*j := by exact_mod_cast eq.symm
      have localGood : ¬p ∣ (term (n+1) - r j / p).den := by
        rcases moebius_eq_or j with h|h|h
        · simp [term,r,mu,h,hp.not_dvd_one]
        · simp [term,r,mu,h, eqQ, div_eq_mul_inv,mul_comm,hp.not_dvd_one]
        · simp only [term,r,mu,h,neg_mul,one_mul,neg_neg,if_true,if_neg (by decide : (-1:ℤ) ≠ 1),zero_div,sub_zero,Rat.den_natCast]
          exact hp.not_dvd_one
      change ¬p ∣ (S n + term (n+1) - R j / p).den
      have step : R j = R (n/p)+r j := by rw [he]; exact nextSum r _
      rw [step, show S n + term (n+1) - (R (n/p)+r j)/p =
        (S n-R (n/p)/p)+(term (n+1)-r j/p) by ring]
      exact add_good hp old localGood
    · rw [Nat.succ_div_of_not_dvd hd, show S n + term (n+1) - R (n/p)/p =
        (S n-R (n/p)/p)+term (n+1) by ring]
      apply add_good hp old
      simp only [term]
      split_ifs
      · simpa only [Rat.den_natCast] using hp.not_dvd_one
      · simpa using hp.not_dvd_one
      · rwa [one_div,Rat.inv_natCast_den_of_pos (by omega)]

theorem missing_dvd {p n : ℕ} (hp : p.Prime) (small : n/p<p) (missing : ¬p ∣ a n) :
    p ∣ (R (n/p)).num.natAbs := by
  let x := R (n/p)
  let y := x / (p:ℚ)
  have good : ¬p ∣ y.den := by
    change ¬p ∣ (S n).den at missing
    have h := sub_good hp missing (correction hp small)
    simpa [sub_sub_cancel] using h
  have eqQ : (x.num:ℚ)*y.den = (p:ℚ)*y.num*x.den := by
    rw [← Rat.mul_den_eq_num x, ← Rat.mul_den_eq_num y]
    dsimp [y]
    field_simp [show (p:ℚ) ≠ 0 by exact_mod_cast hp.ne_zero]
  have eqZ : x.num*(y.den:ℤ) = (p:ℤ)*y.num*x.den := by exact_mod_cast eqQ
  have eqN := congrArg Int.natAbs eqZ
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at eqN
  exact (hp.dvd_mul.mp (show p ∣ x.num.natAbs*y.den by rw [eqN]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)).resolve_right good

end MobiusDenominator
namespace MobiusDenominator
open Nat Finset ArithmeticFunction OeisA80326 Chebyshev

private theorem numerator_bounds {t K : ℕ} (ht : 1 ≤ t) (hle : t ≤ K) :
    0 < (R t).num.natAbs ∧ (R t).num.natAbs ≤ K * lcmUpto K := by
  have val (j : ℕ) (hj : 1 ≤ j) : 0 ≤ r j ∧ r j ≤ 1 := by
    unfold r
    split_ifs <;> constructor <;> first | exact inv_le_one_of_one_le₀ (by exact_mod_cast hj) | positivity
  have lo : 0 < R t := by
    apply Finset.sum_pos'
    · intro j hj; exact (val j (mem_Icc.mp hj).1).1
    · exact ⟨1,mem_Icc.mpr ⟨by decide,ht⟩, by norm_num [r]⟩
  have hi : R t ≤ K := calc
    R t ≤ ∑ _j ∈ Icc 1 t, (1:ℚ) := sum_le_sum (fun j hj => (val j (mem_Icc.mp hj).1).2)
    _ ≤ K := by simpa using (show (t:ℚ) ≤ K by exact_mod_cast hle)
  have aux (s : Finset ℕ) (h : s ⊆ Icc 1 K) : (∑ j ∈ s, r j).den ∣ lcmUpto K := by
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih =>
      rw [sum_insert hj]
      refine (Rat.add_den_dvd_lcm ..).trans (Nat.lcm_dvd ?_ (ih (fun i hi => h (mem_insert_of_mem hi))))
      have mem := h (mem_insert_self ..)
      unfold r
      split_ifs
      · rw [Rat.inv_natCast_den_of_pos (mem_Icc.mp mem).1]
        exact Finset.dvd_lcm mem
      · simp
  have den := Nat.le_of_dvd (lcmUpto_pos K) (aux (Icc 1 t) (Icc_subset_Icc_right hle))
  change (R t).den ≤ _ at den
  have numpos : 0 < (R t).num := Rat.num_pos.mpr lo
  have hnat : ((R t).num.natAbs:ℤ) = (R t).num := Int.natAbs_of_nonneg numpos.le
  constructor
  · exact Int.natAbs_pos.mpr numpos.ne'
  · have H : ((R t).num:ℚ) ≤ K * lcmUpto K := calc
          _ = R t * (R t).den := (Rat.mul_den_eq_num _).symm
          _ ≤ (K:ℚ) * lcmUpto K := by gcongr
    exact_mod_cast (show ((R t).num.natAbs:ℤ) ≤ (K:ℤ)*lcmUpto K by rw [hnat]; exact_mod_cast H)

def cert (K : ℕ) := ∏ t ∈ Icc 1 K, (R t).num.natAbs

theorem deficit_dvd {n K : ℕ} (hK : 1 ≤ K) (hn : n ≤ K^3) :
    primorial n ∣ a n * (primorial (K^2) * cert K) := by
  unfold primorial
  apply prod_primes_dvd _ (fun p hp => (mem_filter.mp hp).2.prime)
  intro p hp
  obtain ⟨mem, prime⟩ := mem_filter.mp hp
  have le : p ≤ n := by simpa using mem
  by_cases yes : p ∣ a n
  · exact dvd_mul_of_dvd_left yes _
  apply dvd_mul_of_dvd_right
  by_cases little : p ≤ K^2
  · exact dvd_mul_of_dvd_left (prime.dvd_primorial_iff.mpr little) _
  apply dvd_mul_of_dvd_right
  have hq : n/p ≤ K := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul prime.pos).mpr
    nlinarith [Nat.mul_le_mul_left (K+1) (show K^2+1 ≤ p by omega)]
  have small : n/p<p := by nlinarith [Nat.one_le_pow 2 K hK, Nat.mul_self_le_mul_self hK]
  have hmem : n/p ∈ Icc 1 K := mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le prime.pos).mpr (by simpa using le), hq⟩
  exact (missing_dvd prime small yes).trans (dvd_prod_of_mem _ hmem)

theorem cubic_bound {n K : ℕ} (hK : 1 ≤ K) (hn : n ≤ K^3) :
    primorial n ≤ a n * (4^(K^2) * (K * lcmUpto K)^K) := by
  have pos : 0 < cert K := Finset.prod_pos fun t ht => (numerator_bounds (mem_Icc.mp ht).1 (mem_Icc.mp ht).2).1
  have bound : cert K ≤ (K*lcmUpto K)^K := calc
    _ ≤ ∏ _t ∈ Icc 1 K, K*lcmUpto K := Finset.prod_le_prod' fun t ht => (numerator_bounds (mem_Icc.mp ht).1 (mem_Icc.mp ht).2).2
    _ = _ := by simp
  have apos : 0 < a n := Rat.den_pos _
  exact (Nat.le_of_dvd (Nat.mul_pos apos (Nat.mul_pos (primorial_pos _) pos)) (deficit_dvd hK hn)).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (primorial_le_four_pow _) bound))

theorem log_deficit {n K : ℕ} (hK : 1 ≤ K) (hn : n ≤ K^3) :
    Real.log (primorial n) - Real.log (a n) ≤ (2*Real.log 4+5)*(K:ℝ)^2 := by
  have h := Real.log_le_log (show (0:ℝ)<primorial n by exact_mod_cast primorial_pos n)
    (show (primorial n:ℝ) ≤ (a n:ℝ) * (4^(K^2)*((K:ℝ)*lcmUpto K)^K) by exact_mod_cast cubic_bound hK hn)
  have apos : (0:ℝ) < a n := by exact_mod_cast (Rat.den_pos _ : 0 < a n)
  have kpos : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have lpos : (0:ℝ) < lcmUpto K := by exact_mod_cast lcmUpto_pos K
  rw [Real.log_mul apos.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_mul kpos.ne' lpos.ne'] at h
  push_cast at h
  have psi := psi_le_const_mul_self kpos.le
  rw [psi_eq_log_lcmUpto] at psi
  have lk := Real.log_le_sub_one_of_pos kpos
  nlinarith [mul_le_mul_of_nonneg_left psi kpos.le, mul_le_mul_of_nonneg_left lk kpos.le]

/-- A bound for every positive index, with an absolute constant. -/
theorem sublinear_deficit (n : ℕ) (hn : 0 < n) :
    0 ≤ Real.log (primorial n) - Real.log (a n) ∧
    Real.log (primorial n) - Real.log (a n) ≤
      4*(2*Real.log 4+5)*(n:ℝ)^(2/3:ℝ) := by
  constructor
  · apply sub_nonneg.mpr
    apply Real.log_le_log (by exact_mod_cast (Rat.den_pos _ : 0 < a n))
    exact_mod_cast Nat.le_of_dvd (primorial_pos n) (denominator_dvd n)
  let x := (n:ℝ)^(1/3:ℝ)
  let K := ⌈x⌉₊
  have nx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 ≤ x := Real.one_le_rpow nx (by norm_num)
  have low : x ≤ K := Nat.le_ceil _
  have high : (K:ℝ) ≤ 2*x := by
    have := Nat.ceil_lt_add_one (show 0≤x by linarith)
    change (⌈x⌉₊:ℝ) ≤ 2*x
    linarith
  have cube : x^3 = n := by
    dsimp [x]; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have sq : x^2 = (n:ℝ)^(2/3:ℝ) := by
    dsimp [x]; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have k1 : 1 ≤ K := by exact_mod_cast hx.trans low
  have nle : n ≤ K^3 := by exact_mod_cast cube ▸ (pow_le_pow_left₀ (by linarith : 0≤x) low 3)
  have C : 0 ≤ 2*Real.log 4+5 := by positivity
  have h := log_deficit k1 nle
  rw [← sq]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ K) high 2) C]
#print axioms sublinear_deficit
end MobiusDenominator

import OMAStatements.S_oeis_a276465

/-! A gap bound on consecutive prime factors of any integer whose decimal divisor sum is integral. -/
namespace OMA.DecimalDivisors
open OMA.S_oeis_a276465


lemma width_mono {d n : ℕ} (h : d ≤ n) : (Nat.digits 10 d).length ≤ (Nat.digits 10 n).length :=
  Nat.le_length_digits_le 10 d n h

lemma split_pow {h L : ℕ} (hh : h ≤ L) : (10:ℕ)^L = 10^(L-h)*10^h := by
  rw [← pow_add, Nat.sub_add_cancel hh]

lemma weight_lt {d L : ℕ} (h : (Nat.digits 10 d).length ≤ L) : (d * 10^(L - (Nat.digits 10 d).length)) < 10^L := by
  rw [split_pow h,mul_comm (10^(L-(Nat.digits 10 d).length))]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_base_pow_length_digits (by decide : 1 < 10)) (by positivity)

lemma total_eq (n : ℕ) : ((∑ d ∈ n.divisors, (d * 10^((Nat.digits 10 n).length - (Nat.digits 10 d).length)) : ℕ) : ℚ) = S n * 10^(Nat.digits 10 n).length := by
  unfold S
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hw := width_mono (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd))
  have hpow : (10:ℚ)^(Nat.digits 10 n).length = 10^((Nat.digits 10 n).length-(Nat.digits 10 d).length)*10^(Nat.digits 10 d).length := by
    rw [← pow_add,Nat.sub_add_cancel hw]
  simp only [frac]
  change _ = (d:ℚ)/10^(Nat.digits 10 d).length * 10^(Nat.digits 10 n).length
  rw [hpow]
  field_simp

lemma integral_iff (n : ℕ) : (∃ z : ℤ, S n = z) ↔ 10^(Nat.digits 10 n).length ∣ (∑ d ∈ n.divisors, (d * 10^((Nat.digits 10 n).length - (Nat.digits 10 d).length)) : ℕ) := by
  have he := total_eq n
  constructor
  · rintro ⟨z,hz⟩
    have hnon : 0 ≤ z := by
      have hS : 0 ≤ S n := by unfold S; apply Finset.sum_nonneg; intro d hd; unfold frac; positivity
      rw [hz] at hS
      exact_mod_cast hS
    refine ⟨z.toNat,?_⟩
    rw [hz,mul_comm] at he
    have hz' : (z:ℚ) = (z.toNat:ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hnon).symm
    rw [hz'] at he
    exact_mod_cast he
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [hz] at he
    push_cast at he
    change S n = (z:ℚ)
    apply (mul_right_cancel₀ (show (10:ℚ)^(Nat.digits 10 n).length ≠ 0 by positivity))
    simpa only [mul_comm] using he.symm

lemma short_complement {b d n : ℕ} (hb : b ∣ n) (hd : d ∣ n) (hn : 0 < n)
    (hbad : ¬ b ∣ d) : d ≤ n / b.minFac := by
  let c := n/d
  have hc : d*c=n := Nat.mul_div_cancel' hd
  have hcop : ¬ b.Coprime c := by
    intro h
    exact hbad (h.dvd_of_dvd_mul_right (hc ▸ hb))
  have hg : 2 ≤ b.gcd c := by
    have hpos : 0 < b.gcd c := Nat.gcd_pos_of_pos_left c (Nat.pos_of_dvd_of_pos hb hn)
    change b.gcd c ≠ 1 at hcop
    omega
  have hq := Nat.minFac_le_of_dvd hg (Nat.gcd_dvd_left b c)
  have hcpos : 0 < c := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.mul_zero] at hc
    omega
  have hqc := hq.trans (Nat.le_of_dvd hcpos (Nat.gcd_dvd_right b c))
  exact (Nat.le_div_iff_mul_le (Nat.minFac_pos b)).mpr (hc ▸ Nat.mul_le_mul_left d hqc)

theorem prime_gap_bound {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (hc : b.Coprime 10)
    (hi : ∃ z : ℤ, S (a*b) = z) : b.minFac < 10*a*a.divisors.card := by
  let n := a*b
  have hn : 0 < n := Nat.mul_pos ha (by omega)
  have hbn : b ∣ n := dvd_mul_left b a
  let L := (Nat.digits 10 n).length
  let h := (Nat.digits 10 (n/b.minFac)).length
  have hh : h ≤ L := width_mono (Nat.div_le_self _ _)
  let T := n.divisors.filter (fun d => b ∣ d)
  let U := ∑ d ∈ T, (d * 10^(L - (Nat.digits 10 d).length))
  have hmem : n ∈ T := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩,hbn⟩
  have hU : 0 < U := by
    apply Finset.sum_pos _ ⟨n,hmem⟩
    intro d hd
    exact Nat.mul_pos (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hn) (by positivity)
  have hbU : b ∣ U := by
    apply Finset.dvd_sum
    intro d hd
    exact dvd_mul_of_dvd_left (Finset.mem_filter.mp hd).2 _
  have hRest : 10^(L-h) ∣ ∑ d ∈ n.divisors with ¬ b ∣ d, (d * 10^(L - (Nat.digits 10 d).length)) := by
    apply Finset.dvd_sum
    intro d hd
    obtain ⟨hd,hnot⟩ := Finset.mem_filter.mp hd
    have hsmall : (Nat.digits 10 d).length ≤ h := width_mono (short_complement hbn (Nat.dvd_of_mem_divisors hd) hn hnot)
    exact dvd_mul_of_dvd_right (pow_dvd_pow 10 (by omega : L-h ≤ L-(Nat.digits 10 d).length)) d
  have hAll : 10^(L-h) ∣ (∑ d ∈ n.divisors, (d * 10^((Nat.digits 10 n).length - (Nat.digits 10 d).length)) : ℕ) :=
    (pow_dvd_pow 10 (Nat.sub_le L h)).trans ((integral_iff n).mp hi)
  have h10U : 10^(L-h) ∣ U := by
    apply (Nat.dvd_add_iff_left hRest).mpr
    simpa only [U,T,Finset.sum_filter_add_sum_filter_not] using (show 10^(L-h) ∣ ∑ d ∈ n.divisors, (d * 10^(L - (Nat.digits 10 d).length)) from hAll)
  have hLow := Nat.le_of_dvd hU ((hc.pow_right (L-h)).mul_dvd_of_dvd_of_dvd hbU h10U)
  have hUpper : U < T.card * 10^L := by
    calc U < ∑ _d ∈ T, 10^L := by
           apply Finset.sum_lt_sum_of_nonempty ⟨n,hmem⟩
           intro d hd
           exact weight_lt (width_mono (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)))
         _ = _ := by simp
  have hbound := hLow.trans_lt hUpper
  rw [split_pow hh] at hbound
  have hmid : b < T.card*10^h := by
    apply (Nat.mul_lt_mul_right (show 0 < 10^(L-h) by positivity)).mp
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hbound
  have hCard : T.card ≤ a.divisors.card := by
    apply Finset.card_le_card_of_injOn (fun d => d/b)
    · intro d hd
      obtain ⟨hdiv,hbd⟩ := Finset.mem_filter.mp hd
      apply Nat.mem_divisors.mpr
      refine ⟨?_,ha.ne'⟩
      apply Nat.dvd_of_mul_dvd_mul_left (show 0 < b by omega)
      rw [Nat.mul_div_cancel' hbd, mul_comm b a]
      exact Nat.dvd_of_mem_divisors hdiv
    · intro d hd e he hde
      have hd' := Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
      have he' := Nat.mul_div_cancel' (Finset.mem_filter.mp he).2
      change d/b = e/b at hde
      exact hd'.symm.trans ((congrArg (fun x : ℕ => b*x) hde).trans he')
  have hqn : b.minFac ∣ n := (Nat.minFac_dvd b).trans hbn
  have hnqpos : 0 < n/b.minFac := Nat.div_pos (Nat.le_of_dvd hn hqn) (Nat.minFac_pos b)
  have hpow := Nat.base_pow_length_digits_le 10 (n/b.minFac) (by decide) hnqpos.ne'
  change 10^h ≤ 10*(n/b.minFac) at hpow
  have hfinal := Nat.mul_lt_mul_of_pos_right (hmid.trans_le (Nat.mul_le_mul hCard hpow)) (Nat.minFac_pos b)
  have hmul := Nat.div_mul_cancel hqn
  calc b.minFac < 10*a*a.divisors.card := by
         apply (Nat.mul_lt_mul_right (by omega : 0 < b)).mp
         calc b.minFac*b = b*b.minFac := Nat.mul_comm _ _
              _ < a.divisors.card*(10*(n/b.minFac))*b.minFac := hfinal
              _ = 10*a*a.divisors.card*b := by
                 calc _ = 10*a.divisors.card*((n/b.minFac)*b.minFac) := by ring
                      _ = _ := by rw [hmul]; dsimp [n]; ring


/-- All prime factors are bounded relative to the product already removed, even
when a factor 2 or 5 prevents cancellation against the decimal denominator. -/
theorem next_prime_bound {a b : ℕ} (ha : 0 < a) (hb : 1 < b)
    (hi : ∃ z : ℤ, S (a*b) = z) : b.minFac ≤ 10*a*a.divisors.card := by
  by_cases h : b.Coprime 10
  · exact (prime_gap_bound ha hb h hi).le
  · obtain ⟨p,hp,hpb,hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hsmall := (Nat.minFac_le_of_dvd hp.two_le hpb).trans (Nat.le_of_dvd (by decide : 0 < 10) hpt)
    have hcard : 0 < a.divisors.card := Finset.card_pos.mpr ⟨a, Nat.mem_divisors.mpr ⟨dvd_refl a,ha.ne'⟩⟩
    exact hsmall.trans (by nlinarith [Nat.one_le_iff_ne_zero.mpr ha.ne',Nat.mul_le_mul (show 1 ≤ a by omega) (show 1 ≤ a.divisors.card by omega)])

/-- An explicit cutoff when a bound on the number of remaining factors is known. -/
lemma cap_mono (k : ℕ) : Monotone ((fun t : ℕ => 10*t^3)^[k]) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro u v h
    exact ih (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left h 3))

lemma le_cap (k a : ℕ) : a ≤ (fun t : ℕ => 10*t^3)^[k] a := by
  induction k generalizing a with
  | zero => exact le_rfl
  | succ k ih =>
    apply le_trans _ (ih (10*a^3))
    have h : a ≤ a^3 := Nat.le_self_pow (by decide) a
    omega

lemma card_increases {a p : ℕ} (ha : 0 < a) (hp : 1 < p) :
    a.divisors.card < (a*p).divisors.card := by
  have hlt : a < a*p := by nlinarith
  have hn : a*p ≠ 0 := by omega
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (Nat.divisors_subset_of_dvd hn (dvd_mul_right a p)) |>.mpr ?_
  refine ⟨a*p,Nat.mem_divisors.mpr ⟨dvd_refl _,hn⟩,?_⟩
  intro hmem
  exact (not_le_of_gt hlt) (Nat.le_of_dvd ha (Nat.dvd_of_mem_divisors hmem))

theorem bounded_completion (k : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hi : ∃ z : ℤ, S (a*b) = z) (hcard : (a*b).divisors.card ≤ a.divisors.card+k) :
    a*b ≤ (fun t : ℕ => 10*t^3)^[k] a := by
  induction k generalizing a b with
  | zero =>
    by_cases he : b=1
    · simp only [he,mul_one,Function.iterate_zero_apply,le_refl]
    · have h := card_increases ha (show 1 < b by omega)
      omega
  | succ k ih =>
    by_cases he : b=1
    · simpa only [he,mul_one] using le_cap (k+1) a
    let p := b.minFac
    have hp : 1 < p := (Nat.minFac_prime he).one_lt
    have hpn := Nat.minFac_dvd b
    let c := b/p
    have heq : (a*p)*c=a*b := by dsimp [c,p]; rw [Nat.mul_assoc,Nat.mul_div_cancel' hpn]
    have hc : 0 < c := Nat.div_pos (Nat.le_of_dvd hb hpn) (by omega)
    have hless := card_increases ha hp
    have hnext : a*p ≤ 10*a^3 := by
      have hh := (next_prime_bound ha (show 1<b by omega) hi).trans (Nat.mul_le_mul_left (10*a) (Nat.card_divisors_le_self a))
      change p ≤ 10*a*a at hh
      calc a*p ≤ a*(10*a*a) := Nat.mul_le_mul_left a hh
           _ = _ := by ring
    have hs := ih (Nat.mul_pos ha hp.le) hc (heq.symm ▸ hi)
      (show ((a*p)*c).divisors.card ≤ (a*p).divisors.card+k by rw [heq]; omega)
    exact heq ▸ hs.trans (cap_mono k hnext)

theorem bounded_divisor_solutions_finite (T : ℕ) :
    {n : ℕ | 0 < n ∧ n.divisors.card ≤ T ∧ ∃ z : ℤ, S n = z}.Finite := by
  apply (Set.finite_Iic ((fun t : ℕ => 10*t^3)^[T] 1)).subset
  rintro n ⟨hn,ht,hi⟩
  have h := bounded_completion T (a:=1) (b:=n) (by decide) hn (by simpa using hi)
    (by simpa using (show n.divisors.card ≤ 1+T by omega))
  change n ≤ (fun t : ℕ => 10*t^3)^[T] 1
  simpa only [one_mul] using h

end OMA.DecimalDivisors

namespace OMA.R_oeis_a276465_R2
open OMA.S_oeis_a276465 OMA.DecimalDivisors

/-- A global bound on the number of divisors of any solution. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → (∃ z : ℤ, S n = z) → n.divisors.card ≤ 48

/-- A finite classification, with a prime bound for pruning the search tree. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → n.divisors.card ≤ 48 →
    n ≤ (fun t : ℕ => 10*t^3)^[48] 1 →
    (∀ a b : ℕ, n = a*b → 0 < a → 1 < b → b.minFac ≤ 10*a*a.divisors.card) →
    10^(Nat.digits 10 n).length ∣
      ∑ d ∈ n.divisors, d * 10^((Nat.digits 10 n).length - (Nat.digits 10 d).length) →
    n = 16450

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276465.main := by
  intro h₁ h₂ n hn
  constructor
  · intro hi
    have ht := h₁ n hn hi
    apply h₂ n hn ht
    · have h := bounded_completion 48 (a:=1) (b:=n) (by decide) hn (by simpa using hi)
          (by simpa using (show n.divisors.card ≤ 1+48 by omega))
      simpa only [one_mul] using h
    · rintro a b rfl ha hb
      exact next_prime_bound ha hb hi
    · exact (integral_iff n).mp hi
  · rintro rfl
    apply (integral_iff 16450).mpr
    exact ⟨9, by decide +kernel⟩

end OMA.R_oeis_a276465_R2

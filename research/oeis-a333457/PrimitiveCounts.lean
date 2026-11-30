import Family

namespace MoranMinima
open Finset OMA.S_oeis_a333457 OMA.R_oeis_a333457_R1

/-- Count qualifying ordered pairs of a prime quotient and a bounded digit sum.
The first component and the second component are both determined by their product. -/
theorem pair_count (k T L P e : ℕ) (S : Finset ℕ) (hk : k > 0)
    (cover : k ∣ (∏ p ∈ S, p)^e)
    (primes : ∀ p ∈ S, Nat.Prime p ∧ p ≤ P)
    (cut : 9*L < T) (size : P*(T+8) < 10^L) :
    moranDivCount k = (((S ×ˢ range T).filter fun z : ℕ × ℕ =>
      0 < z.2 ∧ z.1*z.2 ∣ k ∧ (Nat.digits 10 (z.1*z.2)).sum = z.2)).card := by
  unfold moranDivCount
  symm
  apply Finset.card_bij (fun z _ => z.1*z.2)
  · rintro ⟨p,s⟩ h
    simp only [mem_filter,mem_product,mem_range] at h
    obtain ⟨⟨hp,_⟩,pos,dv,ds⟩ := h
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,hk.ne'⟩,Nat.mul_pos (primes p hp).1.pos pos,?_,?_⟩
    · rw [ds]; exact dvd_mul_left _ _
    · rw [ds,Nat.mul_div_cancel _ pos]; exact (primes p hp).1
  · rintro ⟨p,s⟩ hx ⟨q,t⟩ hy heq
    simp only [mem_filter,mem_product,mem_range] at hx hy
    change p*s=q*t at heq
    have st : s=t := hx.2.2.2.symm.trans ((congrArg (fun d => (Nat.digits 10 d).sum) heq).trans hy.2.2.2)
    subst t
    have pq : p=q := Nat.eq_of_mul_eq_mul_right hx.2.1 heq
    simp [pq]
  · intro d hd
    obtain ⟨dv,dpos,sd,qp⟩ := mem_filter.mp hd
    let s := (Nat.digits 10 d).sum
    let q := d/s
    have fac : q*s=d := Nat.div_mul_cancel sd
    have prime : q.Prime := qp
    have qd : q ∣ d := ⟨s,fac.symm⟩
    have qM := prime.dvd_of_dvd_pow (dvd_trans qd (dvd_trans (Nat.mem_divisors.mp dv).1 cover))
    obtain ⟨p,hp,dvd⟩ := (prime.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp qM
    have mem : q ∈ S := ((Nat.prime_dvd_prime_iff_eq prime (primes p hp).1).mp dvd) ▸ hp
    have pos : 0<s := Nat.pos_of_dvd_of_pos sd dpos
    have ds : (Nat.digits 10 (q*s)).sum = s := by rw [fac]
    have lt := cofactor_lt cut size (primes q mem).2 ds
    exact ⟨(q,s),mem_filter.mpr ⟨mem_product.mpr ⟨mem,mem_range.mpr lt⟩,pos,fac ▸ (Nat.mem_divisors.mp dv).1,ds⟩,fac⟩

/-- A least witness divides the product of the small-cofactor LCM and its
squarefree radical. In particular large prime factors require no powers. -/
theorem primitive_dvd (k b : ℕ) (hk : 0 < k) (digits : k < 10^b)
    (primitive : (k.divisors.filter IsMoran).lcm id = k) :
    k ∣ (Icc 1 (9*b)).lcm id * ∏ p ∈ k.primeFactors, p := by
  conv_lhs => rw [← primitive]
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨dv,pos,sd,qp⟩ := mem_filter.mp hd
  let s := (Nat.digits 10 d).sum
  let q := d/s
  have fac : q*s=d := Nat.div_mul_cancel sd
  have dk := (Nat.mem_divisors.mp dv).1
  have qd : q ∣ d := ⟨s,fac.symm⟩
  have qk := (show Nat.Prime q from qp).mem_primeFactors (dvd_trans qd dk) hk.ne'
  have len := (Nat.digits_length_le_iff (b:=10) (by decide) d).mpr ((Nat.le_of_dvd hk dk).trans_lt digits)
  have sum := (Nat.digits 10 d).sum_le_card_nsmul 9 fun i hi =>
    Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hi)
  rw [smul_eq_mul] at sum
  have sm : s ∈ Icc 1 (9*b) := mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos sd pos,by dsimp [s]; omega⟩
  change d ∣ _
  rw [← fac,Nat.mul_comm q s]
  exact Nat.mul_dvd_mul (dvd_lcm (f:=id) sm) (dvd_prod_of_mem (fun p : ℕ => p) qk)

end MoranMinima

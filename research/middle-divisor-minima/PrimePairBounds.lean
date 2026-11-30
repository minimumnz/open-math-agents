import FullGrowth

/-! A uniform size restriction on minima containing two primes larger than their
remaining cofactor. The two prime exponents may both be one or both be two. -/

namespace MiddleDivisorMinima
open OMA.S_oeis_a354385

private theorem cell_of_pair {s p q r : ℕ} (sp : 0 < s) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (sq : s < p) (pq : p < q) (er : r=1 ∨ r=2) :
    ∃ k : ℕ, 2*s ≤ k ∧ k ≤ 4*s^2 ∧ (window s k).card=shiftedCount s (q^r) (p^r) := by
  let u := q^r
  let v := p^r
  have vp : 0 < v := pow_pos hp.pos _
  by_cases empty : shiftedCount s u v=0
  · exact ⟨4*s^2,by nlinarith only [Nat.le_pow (a:=s) (by decide : 0<2)],
      le_rfl,by rw [window_terminal,Finset.card_empty];exact empty.symm⟩
  let k := 2*s*u/v
  have avoid : ¬v ∣ 2*s*u := by
    intro hit
    have div : p ∣ 2*s*u := dvd_trans (dvd_pow_self _ (show r ≠ 0 by omega)) hit
    rcases hp.dvd_mul.mp div with left|right
    · rcases hp.dvd_mul.mp left with two|sm
      · have same := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp two
        rw [same] at op
        exact (by decide : ¬ Odd 2) op
      · exact sq.not_ge (Nat.le_of_dvd sp sm)
    · exact pq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow right))
  have low : k*v < 2*s*u := lt_of_le_of_ne (Nat.div_mul_le_self _ _) (by
    intro eq;exact avoid ⟨k,eq.symm.trans (Nat.mul_comm _ _)⟩)
  have high : 2*s*u < (k+1)*v := (Nat.div_lt_iff_lt_mul vp).mp (Nat.lt_succ_self k)
  have kl : 2*s ≤ k := (Nat.le_div_iff_mul_le vp).mpr
    (Nat.mul_le_mul_left (2*s) (Nat.pow_le_pow_left pq.le r))
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < (shifted s u v).card from Nat.pos_of_ne_zero empty)
  obtain ⟨mem,cut,_⟩ := Finset.mem_filter.mp hd
  have ds := Nat.le_of_dvd sp (Nat.dvd_of_mem_divisors mem)
  have ub := Nat.mul_le_mul_right v (Nat.pow_le_pow_left ds 2)
  have kh : k ≤ 4*s^2 := Nat.le_of_mul_le_mul_right (by
    nlinarith only [low,cut,ub] : k*v ≤ 4*s^2*v) vp
  exact ⟨k,kl,kh,congrArg Finset.card (rational_window low high)⟩

/-- Any pair of large primes of equal exponent one or two can be replaced at
the same middle-divisor count by an odd witness polynomially bounded in s. -/
theorem pair_representative :
    ∃ S : ℕ, ∀ s ≥ S, ∀ p q r : ℕ, Odd s → p.Prime → q.Prime → Odd p → Odd q →
      s < p → p < q → (r=1 ∨ r=2) →
      ∃ n ≤ s^(50*r+2), Odd n ∧ midCount n=midCount (p^r*(q^r*s)) := by
  obtain ⟨B,cubes⟩ := eventual_cube_primes
  refine ⟨max 5000 B,?_⟩
  intro s sb p q r os hp hq op oq ps pq er
  have big : 5000 ≤ s := by omega
  have sp : 0 < s := by omega
  obtain ⟨k,kl,kh,match'⟩ := cell_of_pair sp hp hq op ps pq er
  have kl' : 2*s^2 ≤ k*s := by nlinarith only [Nat.mul_le_mul_right s kl]
  have kh' : k*s ≤ 4*(s^2)^2 := by
    have zz := Nat.mul_le_mul_right s kh
    have extra : s^3 ≤ s^4 := Nat.pow_le_pow_right sp (by decide)
    nlinarith only [zz,extra]
  obtain ⟨P,Q,hP,hQ,ps',pq',pc,qc,low,high⟩ := primes_in_cell cubes (by omega) big kl' kh' er
  have sP : s < P := (Nat.le_pow (by decide : 0<2)).trans_lt ps'
  have oP := hP.odd_of_ne_two (by omega)
  have oQ := hQ.odd_of_ne_two (by omega)
  have lo : k*P^r < 2*s*Q^r := Nat.lt_of_mul_lt_mul_left (show s*(k*P^r)<s*(2*s*Q^r) by
    nlinarith only [low])
  have mul := Nat.mul_le_mul_right (P^r) (show k*s+1 ≤ (k+1)*s by nlinarith only [sp])
  have hi : 2*s*Q^r < (k+1)*P^r := Nat.lt_of_mul_lt_mul_left (show s*(2*s*Q^r)<s*((k+1)*P^r) by
    nlinarith only [high,mul])
  have hit : shiftedCount s (Q^r) (P^r) = shiftedCount s (q^r) (p^r) :=
    (congrArg Finset.card (rational_window lo hi)).symm.trans match'
  have boundQ : Q ≤ 6*s^26 := qc.trans (by
    have up := Nat.mul_le_mul_left (3*s^2) pc;nlinarith only [up])
  have prod : P*Q ≤ 12*s^50 := by nlinarith only [Nat.mul_le_mul pc boundQ]
  have growth : P^r*(Q^r*s) ≤ s^(50*r+2) := calc
    _ = (P*Q)^r*s := by rw [mul_pow];ring
    _ ≤ (12*s^50)^r*s := Nat.mul_le_mul_right s (Nat.pow_le_pow_left prod _)
    _ = 12^r*s*s^(50*r) := by rw [mul_pow,pow_mul];ring
    _ ≤ s^2*s^(50*r) := Nat.mul_le_mul_right _ (by
      rw [pow_two];exact Nat.mul_le_mul_right s (by rcases er with rfl|rfl <;> omega))
    _ = _ := by rw [pow_add];ring
  refine ⟨P^r*(Q^r*s),growth,oP.pow.mul (oQ.pow.mul os),?_⟩
  have old := auxiliary_layers os hp hq op oq ps pq
  have new := auxiliary_layers os hP hQ oP oQ sP pq'
  rcases er with rfl|rfl
  · simp only [pow_one] at hit ⊢
    rw [old.1,new.1,hit]
  · rw [old.2,new.2,hit]

/-- In particular a minimum of this shape satisfies the size bound itself. -/
theorem pair_bound_for_minima :
    ∃ S : ℕ, ∀ s ≥ S, ∀ p q r m : ℕ, Odd s → p.Prime → q.Prime → Odd p → Odd q →
      s < p → p < q → (r=1 ∨ r=2) → 0 < m → a m=p^r*(q^r*s) → a m ≤ s^(50*r+2) := by
  obtain ⟨S,rep⟩ := pair_representative
  refine ⟨S,?_⟩
  intro s sb p q r m os hp hq op oq ps pq er mp eq
  obtain ⟨n,cap,on,count⟩ := rep s sb p q r os hp hq op oq ps pq er
  have spec := (OMA.R_oeis_a354385_R1.least_spec mp).2.1
  rw [←eq,spec] at count
  exact (Nat.sInf_le (s:={z : ℕ | Odd z ∧ midCount z=m}) ⟨on,count⟩).trans cap

end MiddleDivisorMinima

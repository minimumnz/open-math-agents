import OMAReductions.R_oeis_a360633_R2

namespace GreedyProducts
open OMA.S_oeis_a360633 OMA.R_oeis_a360633_R2

/-- Admissibility at a later turn implies admissibility at an earlier turn for
the same axis. A collision among old products persists when the prefix grows. -/
theorem restrict_good {s t m : ℕ} (hs : 2 ≤ s) (hst : s ≤ t) (hturn : s%2=t%2)
    (hm : 0 < m) (h : good (prefixList t ++ [m])) : good (prefixList s ++ [m]) := by
  have lift (i : ℕ) (hi : i < s) := prefixList_getD_mono hi hst
  by_cases parity : s%2=0
  · apply (good_append_even_iff hs parity hm).2
    intro i j k hi hj hk ei oj ok eq
    have ht := (good_append_even_iff (by omega : 2 ≤ t) (by omega) hm).1 h
    exact ht i j k (by omega) (by omega) (by omega) ei oj ok (by
      simpa only [lift i hi,lift j hj,lift k hk] using eq)
  · apply (good_append_odd_iff hs (by omega) hm).2
    intro i j k hi hj hk ei ej ok eq
    have ht := (good_append_odd_iff (by omega : 2 ≤ t) (by omega) hm).1 h
    exact ht i j k (by omega) (by omega) (by omega) ei ej ok (by
      simpa only [lift i hi,lift j hj,lift k hk] using eq)

theorem axis_strict {s t : ℕ} (hst : s < t) (hturn : s%2=t%2) : (a360613 (s+1)) < (a360613 (t+1)) := by
  by_cases hs : 2 ≤ s
  · have le := a360613_succ_le s ((a360613 (t+1))) (term_pos t)
      (restrict_good hs hst.le hturn (term_pos t) (a360613_succ_mem t).2)
    exact lt_of_le_of_ne le (fun e => (ne_of_lt hst) (term_inj (by omega) (by omega) e))
  · have past : 1 < t := by omega
    have ne : (a360613 (t+1)) ≠ 1 := by
      intro e
      have := term_inj (i:=t) (j:=1) (by omega) (by omega) (e.trans term_one.symm)
      omega
    have small : (a360613 (s+1))=1 := by interval_cases s <;> first | exact term_zero | exact term_one
    rw [small]
    have := term_pos t
    omega

theorem axis_lower (n : ℕ) : n+1 ≤ (a360613 ((2*n)+1)) ∧ n+1 ≤ (a360613 ((2*n+1)+1)) := by
  induction n with
  | zero => simp [term_zero,term_one]
  | succ n ih =>
    have row := axis_strict (s:=2*n) (t:=2*(n+1)) (by omega) (by omega)
    have col := axis_strict (s:=2*n+1) (t:=2*(n+1)+1) (by omega) (by omega)
    omega

/-- Coverage of m is completely decided by the first m rows and m columns. -/
theorem coverage_window (m : ℕ) :
    (∃ n k, 0 < n ∧ 0 < k ∧ A n k=m) ↔
      ∃ n ≤ m, ∃ k ≤ m, 0 < n ∧ 0 < k ∧ A n k=m := by
  constructor
  · rintro ⟨n,k,hn,hk,hm⟩
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have aq : 2*(a+1)-1=2*a+1 := by omega
    have bq : 2*(b+1)=(2*b+1)+1 := by omega
    unfold A at hm
    rw [aq,bq] at hm
    change (a360613 ((2*a)+1))*(a360613 ((2*b+1)+1))=m at hm
    have row := axis_lower a |>.1
    have col := axis_lower b |>.2
    have hleft : (a360613 ((2*a)+1)) ≤ m := by rw [← hm]; nlinarith [term_pos (2*b+1)]
    have hright : (a360613 ((2*b+1)+1)) ≤ m := by rw [← hm]; nlinarith [term_pos (2*a)]
    exact ⟨_,by omega,_,by omega,hn,hk,by simpa only [A,aq,bq] using hm⟩
  · rintro ⟨n,_,k,_,hn,hk,hm⟩
    exact ⟨n,k,hn,hk,hm⟩

/-- The first occurrence of a prime factor must be the prime itself. -/
theorem first_divisor {p t : ℕ} (hp : p.Prime) (hd : p ∣ (a360613 (t+1))) :
    ∃ i ≤ t, (a360613 (i+1))=p ∧ ∀ j < i, (a360613 (j+1)) < p := by
  obtain ⟨i,_,eq,prior⟩ := prime_barrier hp
  refine ⟨i,?_,eq,prior⟩
  by_contra! hi
  exact (prior t hi).not_ge (Nat.le_of_dvd (term_pos t) hd)


/-- Each smaller prime already occupies a distinct position beyond the two
initial ones when the running sequence reaches p. -/
theorem barrier_rank {p t : ℕ} (hp : p.Prime) (atp : (a360613 (t+1))=p) :
    ((Finset.range p).filter Nat.Prime).card + 2 ≤ t := by
  classical
  let S := (Finset.range p).filter Nat.Prime
  have tge : 2 ≤ t := by
    by_contra! ht
    have hh := hp.two_le
    interval_cases t <;> simp only [term_zero,term_one] at atp <;> omega
  have locate (q : ↥S) : ∃ i : ℕ, 2 ≤ i ∧ i < t ∧ (a360613 (i+1)) = q.val := by
    obtain ⟨hq,prime⟩ := Finset.mem_filter.mp q.property
    have small := Finset.mem_range.mp hq
    obtain ⟨i,_,val,prior⟩ := prime_barrier prime
    have ge : 2 ≤ i := by
      by_contra! hi
      have hh := prime.two_le
      interval_cases i <;> simp only [term_zero,term_one] at val <;> omega
    refine ⟨i,ge,?_,val⟩
    rcases lt_trichotomy i t with good | same | past
    · exact good
    · subst i
      omega
    · have := prior t past
      omega
  choose pos ge lt val using locate
  let f (q : ↥S) : Fin (t-2) := ⟨pos q-2,by have := ge q; have := lt q; omega⟩
  have inj : Function.Injective f := by
    intro a b eq
    have digits := congrArg Fin.val eq
    change pos a-2=pos b-2 at digits
    have eqPos : pos a = pos b := by have := ge a; have := ge b; omega
    exact Subtype.ext ((val a).symm.trans ((congrArg (fun i : ℕ => a360613 (i + 1)) eqPos).trans (val b)))
  have count := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,Fintype.card_fin] at count
  change S.card + 2 ≤ t
  omega


/-- At the prime barrier the first floor((pi(p)+2)/2) entries of each axis
are all at most p. Here n is the zero-based axis index. -/
theorem both_axes_below {p n : ℕ} (hp : p.Prime)
    (hn : 2*n+1 ≤ ((Finset.range p).filter Nat.Prime).card+2) :
    a360613 (2*n+1) ≤ p ∧ a360613 (2*n+2) ≤ p := by
  obtain ⟨t,_,atp,before⟩ := prime_barrier hp
  have rank := barrier_rank hp atp
  have bounded (j : ℕ) (hj : j ≤ t) : a360613 (j+1) ≤ p := by
    rcases lt_or_eq_of_le hj with lt | rfl
    · exact (before j lt).le
    · exact atp.le
  exact ⟨bounded (2*n) (by omega), bounded (2*n+1) (by omega)⟩

end GreedyProducts

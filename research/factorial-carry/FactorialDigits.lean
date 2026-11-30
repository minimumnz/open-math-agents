import OMAStatements.S_oeis_a279732

namespace FactorialDigits
open OMA.S_oeis_a279732

/-- A saturated low factorial block forces each of its digits to be maximal. -/
lemma full_digit {s i : ℕ} (hs : (i+1).factorial ∣ s+1) : fdigit s i = i := by
  obtain ⟨t,ht⟩ := hs
  cases t with
  | zero => simp at ht
  | succ t =>
    have hf := Nat.factorial_pos i
    let q := (i+1)*t+i
    have he : s = (i.factorial-1) + i.factorial*q := by
      have hq : (i+1).factorial * (t+1) = i.factorial*q+i.factorial := by
        simp only [Nat.factorial_succ,q]
        ring
      omega
    unfold fdigit
    rw [he, Nat.add_mul_div_left _ _ hf]
    rw [Nat.div_eq_of_lt (by omega : i.factorial-1 < i.factorial)]
    simp [q, Nat.add_mod]

/-- Carry-free addition to a saturated block requires all matching digits
of the addend to vanish. -/
theorem factorial_dvd_addend (k s m : ℕ) (hs : k.factorial ∣ s+1)
    (hn : NoCarry s m) : k.factorial ∣ m := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · simp [hk]
    have hd : k.factorial ∣ m := ih ((Nat.factorial_dvd_factorial (by omega : k ≤ k+1)).trans hs)
    have hc := hn k (by omega)
    rw [full_digit hs] at hc
    have hz : fdigit m k = 0 := by omega
    obtain ⟨t,rfl⟩ := hd
    unfold fdigit at hz
    rw [Nat.mul_div_cancel_left _ (Nat.factorial_pos _)] at hz
    obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hz
    exact ⟨q,by rw [hq,Nat.factorial_succ]; ring⟩

theorem saturation_persists (k s m : ℕ) (hs : k.factorial ∣ s+1)
    (hn : NoCarry s m) : k.factorial ∣ s+m+1 := by
  have h := dvd_add hs (factorial_dvd_addend k s m hs hn)
  simpa only [Nat.add_right_comm s m 1] using h

lemma zero_digit {i m : ℕ} (hd : (i+1).factorial ∣ m) : fdigit m i = 0 := by
  obtain ⟨t,rfl⟩ := hd
  have he : (i+1).factorial*t = i.factorial*((i+1)*t) := by
    rw [Nat.factorial_succ]; ring
  unfold fdigit
  rw [he, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
  simp

/-- When the positions below k are full, testing any prospective term below
(k+2)! reduces to a divisibility test and just the two displayed digits. -/
theorem two_digit_test {k s m : ℕ} (hk : 0 < k) (hs : k.factorial ∣ s+1)
    (hm : m < (k+2).factorial) :
    NoCarry s m ↔ k.factorial ∣ m ∧ fdigit s k + fdigit m k ≤ k ∧
      fdigit s (k+1) + fdigit m (k+1) ≤ k+1 := by
  constructor
  · intro h
    exact ⟨factorial_dvd_addend k s m hs h,h k hk,h (k+1) (by omega)⟩
  rintro ⟨hd,h0,h1⟩ i hi
  by_cases hl : i < k
  · have h := zero_digit ((Nat.factorial_dvd_factorial (by omega : i+1 ≤ k)).trans hd)
    rw [h,Nat.add_zero]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  by_cases he : i = k
  · simpa [he] using h0
  by_cases he' : i = k+1
  · simpa [he'] using h1
  have him : m < i.factorial := hm.trans_le (Nat.factorial_le (by omega))
  have hz : fdigit m i = 0 := by simp [fdigit,Nat.div_eq_of_lt him]
  rw [hz,Nat.add_zero]
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))

end FactorialDigits

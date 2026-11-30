import OMAStatements.S_oeis_a354385

/-! Discrete divisor windows for the growth argument for OEIS A354385. -/

namespace MiddleDivisorMinima

/-- The shifted middle-divisor count at the midpoint of a grid cell of width 1/(2s). -/
def window (s k : ℕ) : Finset ℕ :=
  s.divisors.filter (fun d => d^2 ≤ k ∧ k < 4*d^2)

/-- Moving one grid cell to the right loses at most one divisor. -/
theorem window_drop (s k : ℕ) : (window s k).card ≤ (window s (k+1)).card+1 := by
  classical
  let lost := (window s k).filter (fun d => k+1 = 4*d^2)
  have unique : lost.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ea := (Finset.mem_filter.mp ha).2
    have eb := (Finset.mem_filter.mp hb).2
    have eq : a^2 = b^2 := by omega
    exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp eq
  have cover : window s k ⊆ window s (k+1) ∪ lost := by
    intro d hd
    obtain ⟨mem,lo,hi⟩ := Finset.mem_filter.mp hd
    by_cases boundary : k+1 = 4*d^2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd,boundary⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,by omega,by omega⟩)
  have := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega

theorem window_terminal (s : ℕ) : window s (4*s^2) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨mem,_,hi⟩ := Finset.mem_filter.mp hd
  have le := Nat.le_of_dvd ((Nat.mem_divisors.mp mem).2.bot_lt) (Nat.dvd_of_mem_divisors mem)
  have := Nat.pow_le_pow_left le 2
  omega

/-- Starting at any occupied grid cell and sweeping to the right realizes every
smaller count, even when the sweep temporarily increases the count. -/
theorem window_intermediate {s b k : ℕ} (hk : k ≤ 4*s^2) (hb : b ≤ (window s k).card) :
    ∃ j ∈ Finset.Icc k (4*s^2), (window s j).card = b := by
  classical
  let candidates := (Finset.Icc k (4*s^2)).filter (fun j => b ≤ (window s j).card)
  have mem : k ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hk⟩,hb⟩
  let j := candidates.max' ⟨k,mem⟩
  have hj : j ∈ candidates := candidates.max'_mem _
  obtain ⟨range,lb⟩ := Finset.mem_filter.mp hj
  refine ⟨j,range,?_⟩
  by_contra! different
  have high := (Finset.mem_Icc.mp range).2
  have last : j ≠ 4*s^2 := by
    rintro eq
    rw [eq,window_terminal,Finset.card_empty] at lb different
    omega
  have drop := window_drop s j
  have succ : j+1 ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp range).1;omega,by omega⟩,by omega⟩
  have impossible : j+1 ≤ j := Finset.le_max' _ _ succ
  omega

/-- A rational shift u/v in the interior of the cell yields exactly its divisor set. -/
theorem rational_window {s k u v : ℕ} (lo : k*v < 2*s*u) (hi : 2*s*u < (k+1)*v) :
    window s k = s.divisors.filter (fun d => s*u ≤ 2*d^2*v ∧ d^2*v < 2*s*u) := by
  ext d
  simp only [window,Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨left,right⟩
    have a := Nat.mul_le_mul_right v left
    have b := Nat.mul_le_mul_right v (show k+1 ≤ 4*d^2 by omega)
    constructor <;> nlinarith only [lo,hi,a,b]
  · rintro ⟨left,right⟩
    constructor
    · by_contra! bad
      have a := Nat.mul_le_mul_right v (show k+1 ≤ d^2 by omega)
      omega
    · by_contra! bad
      have b := Nat.mul_le_mul_right v bad
      nlinarith only [lo,left,b]

/-- At an odd integer shift, neither boundary is attained. -/
theorem odd_integer_window {s t : ℕ} (os : Odd s) (ot : Odd t) :
    window s (2*(s*t)) = s.divisors.filter (fun d => s*t ≤ 2*d^2 ∧ d^2 < 2*(s*t)) := by
  ext d
  simp only [window,Finset.mem_filter]
  apply and_congr_right
  intro mem
  have ds : Odd d := os.of_dvd_nat (Nat.dvd_of_mem_divisors mem)
  obtain ⟨a,ha⟩ := os.mul ot
  obtain ⟨b,hb⟩ := ds.pow (n:=2)
  omega

/-- The grid cell immediately right of 2s gives the central count for odd s. -/
theorem central_window {s : ℕ} (od : Odd s) :
    (window s (2*s)).card = OMA.S_oeis_a354385.midCount s := by
  simpa [OMA.S_oeis_a354385.midCount] using
    congrArg Finset.card (odd_integer_window od (by decide : Odd 1))

end MiddleDivisorMinima

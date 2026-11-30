import RationalBoxes

namespace FriendlyGaussian.Box

/-- Number of lattice units per unit of the real line. -/
def scale : ℚ := 2^768

private theorem scale_pos : 0 < scale := by unfold scale; positivity

def rounded (a : Box) : Box :=
  ⟨(⌊a.lo * scale⌋ : ℚ) / scale, (⌈a.hi * scale⌉ : ℚ) / scale⟩

theorem Holds.rounded {a : Box} {x : ℝ} (h : a.Holds x) : a.rounded.Holds x := by
  apply h.widen
  · exact (div_le_iff₀ scale_pos).2 (Int.floor_le _)
  · exact (le_div_iff₀ scale_pos).2 (Int.le_ceil _)

/-- Square-root endpoints are integers on the same dyadic lattice. -/
def rootCandidate (q : ℚ) : ℕ := (⌊q * scale^2⌋.toNat).sqrt

def rootBox (a : Box) : Box :=
  ⟨(rootCandidate a.lo : ℚ)/scale, ((rootCandidate a.hi : ℚ)+1)/scale⟩

private theorem rootCandidate_bounds (q : ℚ) (hq : 0≤q) :
    (rootCandidate q : ℚ)^2 ≤ q * scale^2 ∧ q * scale^2 < ((rootCandidate q : ℚ)+1)^2 := by
  let k := ⌊q * scale^2⌋
  have hk : 0≤k := Int.floor_nonneg.mpr (mul_nonneg hq (sq_nonneg _))
  have cast : (k.toNat : ℚ) = (k : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hk
  have lo : (k.toNat.sqrt : ℚ)^2 ≤ (k.toNat : ℚ) := by exact_mod_cast Nat.sqrt_le' k.toNat
  have hi : (k.toNat : ℚ)+1 ≤ ((k.toNat.sqrt : ℚ)+1)^2 := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_sqrt' k.toNat)
  rw [cast] at lo hi
  exact ⟨lo.trans (Int.floor_le _), (Int.lt_floor_add_one _).trans_le hi⟩

theorem Holds.rootBox {a : Box} {x : ℝ} (h : a.Holds x) (h0 : 0≤a.lo) :
    a.rootBox.Holds (Real.sqrt x) := by
  have ha : (0:ℝ)≤a.lo := by exact_mod_cast h0
  have hx := ha.trans h.1
  have hab : a.lo≤a.hi := by exact_mod_cast h.1.trans h.2
  have sl := (rootCandidate_bounds a.lo h0).1
  have su := (rootCandidate_bounds a.hi (h0.trans hab)).2
  have s : (0:ℝ)<scale := by exact_mod_cast scale_pos
  have l : (rootCandidate a.lo : ℝ)^2 ≤ (a.lo:ℝ)*(scale:ℝ)^2 := by exact_mod_cast sl
  have u : (a.hi:ℝ)*(scale:ℝ)^2 < ((rootCandidate a.hi : ℝ)+1)^2 := by exact_mod_cast su
  change (((rootCandidate a.lo : ℚ)/scale : ℚ):ℝ) ≤ _ ∧ _ ≤ ((((rootCandidate a.hi : ℚ)+1)/scale : ℚ):ℝ)
  push_cast
  constructor
  · apply (div_le_iff₀ s).2
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) s.le)
    rw [mul_pow,Real.sq_sqrt hx]
    exact l.trans (mul_le_mul_of_nonneg_right h.1 (sq_nonneg _))
  · apply (le_div_iff₀ s).2
    apply le_of_sq_le_sq _ (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    rw [mul_pow,Real.sq_sqrt hx]
    exact (mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)).trans u.le

#print axioms Holds.rounded
#print axioms Holds.rootBox
end FriendlyGaussian.Box

import Mathlib

/-! Arithmetic of the two factorial digits in one stage of OEIS A279732. -/
namespace FactorialPacking

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n + (n+1)

lemma twice_tri (n : ℕ) : 2 * tri n = n * (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tri, Nat.mul_add, ih]; ring

lemma self_le_tri (n : ℕ) : n ≤ tri n := by
  cases n with
  | zero => decide
  | succ n => simp [tri]

lemma split_tri (x : ℕ) : ∃ b u, x = tri b + u ∧ u ≤ b := by
  induction x with
  | zero => exact ⟨0,0,rfl,le_rfl⟩
  | succ x ih =>
    obtain ⟨b,u,rfl,hu⟩ := ih
    by_cases h : u = b
    · exact ⟨b+1,0,by simp [tri,h]; omega, Nat.zero_le _⟩
    · exact ⟨b,u+1,by omega,by omega⟩

/-- x unused lower units, d nonempty blocks, a positive lower digits,
and c units of leading cost beyond one plain term in each block. -/
inductive Schedule : ℕ → ℕ → ℕ → ℕ → Prop
  | empty : Schedule 0 0 0 0
  | block {b u d a c : ℕ} (hb : 0 < b) (hu : u ≤ b)
      (tail : Schedule u d a c) :
      Schedule (tri b + u) (d+1) (b+a) (b+c+a)

theorem schedule_exists (x : ℕ) : ∃ d a c, Schedule x d a c := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · subst x; exact ⟨0,0,0,.empty⟩
    obtain ⟨b,u,he,hu⟩ := split_tri x
    have hb : 0 < b := by
      by_contra! hh
      have hb0 : b = 0 := by omega
      simp [hb0,tri] at he hu
      omega
    have htri := self_le_tri b
    obtain ⟨d,a,c,ht⟩ := ih u (by omega)
    exact ⟨d+1,b+a,b+c+a,he ▸ .block hb hu ht⟩

theorem schedule_budget {x d a c : ℕ} (H : Schedule x d a c) :
    d + a ≤ 2*x ∧ tri d + c ≤ 4*x := by
  induction H with
  | empty => decide
  | @block b u d a c hb hu ht ih =>
    have h := self_le_tri b
    obtain ⟨hlen,hcost⟩ := ih
    simp only [tri]
    constructor <;> omega

/-- From stage 32 on, the next digit supplies the entire clearing budget
for any remainder left by the preceding triangular packing. -/
theorem large_stage_clears {j h r d a c : ℕ}
    (hj : 32 ≤ j) (hr : r ≤ h) (hh : tri h < j)
    (H : Schedule r d a c) : tri d + c ≤ j := by
  have hsq := twice_tri h
  have hr2 : r*r ≤ h*h := Nat.mul_self_le_mul_self hr
  have hb := (schedule_budget H).2
  by_cases hs : r < 8
  · omega
  · have hmul : 8*r ≤ r*r := Nat.mul_le_mul_right r (by omega)
    nlinarith

end FactorialPacking

namespace FactorialPacking

/-- The triangular quotient and remainder, specified without square roots. -/
def split : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | x+1 =>
    let (b,u) := split x
    if u < b then (b,u+1) else (b+1,0)

lemma split_spec (x : ℕ) : x = tri (split x).1 + (split x).2 ∧
    (split x).2 ≤ (split x).1 := by
  induction x with
  | zero => decide
  | succ x ih =>
    rcases he : split x with ⟨b,u⟩
    simp only [he] at ih
    simp only [split,he]
    split_ifs with h <;> simp only [tri, Nat.add_zero] <;> omega

lemma tri_mono : Monotone tri :=
  monotone_nat_of_le_succ (fun n => by simp [tri])

lemma split_unique {b u x : ℕ} (he : x = tri b + u) (hu : u ≤ b) :
    split x = (b,u) := by
  have hs := split_spec x
  rcases hh : split x with ⟨p,v⟩
  simp only [hh] at hs
  have hp : p = b := by
    rcases lt_trichotomy p b with h|h|h
    · have ha := tri_mono (show p+1 ≤ b by omega)
      rw [tri] at ha
      omega
    · exact h
    · have ha := tri_mono (show b+1 ≤ p by omega)
      rw [tri] at ha
      omega
  subst p
  congr 1
  omega

lemma remainder_lt {x : ℕ} (hx : x ≠ 0) : (split x).2 < x := by
  have ⟨he,hu⟩ := split_spec x
  have hs := self_le_tri (split x).1
  by_contra! hh
  have hb : (split x).1 = 0 := by omega
  simp [hb,tri] at he hu
  omega

/-- Number of nonempty blocks, number of positive lower digits, weighted cost. -/
def pack (x : ℕ) : ℕ × ℕ × ℕ :=
  if _h : x = 0 then (0,0,0) else
    let tail := pack (split x).2
    let b := (split x).1
    (tail.1+1,b+tail.2.1,b+tail.2.2+tail.2.1)
termination_by x
decreasing_by exact remainder_lt _h

theorem pack_schedule (x : ℕ) : Schedule x (pack x).1 (pack x).2.1 (pack x).2.2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · subst x; simpa [pack] using Schedule.empty
    have hs := split_spec x
    have ht := ih (split x).2 (remainder_lt hx)
    have hb : 0 < (split x).1 := by
      by_contra! h
      have hz : (split x).1 = 0 := by omega
      simp [hz,tri] at hs
      omega
    have H := Schedule.block hb hs.2 ht
    rw [← hs.1] at H
    rw [pack, dif_neg hx]
    exact H

def residue : ℕ → ℕ
  | 0 => 0
  | j+1 => (split (j+1 - (pack (residue j)).2.2)).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem every_stage_clears (j : ℕ) :
    tri (pack (residue j)).1 + (pack (residue j)).2.2 ≤ j+1 := by
  by_cases small : j < 31
  · have finite : ∀ i : Fin 31, tri (pack (residue i.val)).1 +
        (pack (residue i.val)).2.2 ≤ i.val+1 := by decide +kernel
    exact finite ⟨j,small⟩
  cases j with
  | zero => omega
  | succ k =>
    let z := k+1 - (pack (residue k)).2.2
    have hs := split_spec z
    apply large_stage_clears (h := (split z).1) (r := residue (k+1))
      (by omega) hs.2 _ (pack_schedule _)
    have : z ≤ k+1 := Nat.sub_le _ _
    omega

theorem cost_recursion {b u : ℕ} (hb : 0 < b) (hu : u ≤ b) :
    let x := b * (b+1) / 2 + u
    (pack x).2.1 = b + (pack u).2.1 ∧
    (pack x).2.2 = b + (pack u).2.2 + (pack u).2.1 := by
  have ht := twice_tri b
  have he : b * (b+1) / 2 + u = tri b + u := by omega
  have hh := split_unique he hu
  have hn := self_le_tri b
  have hx : b * (b+1) / 2 + u ≠ 0 := by omega
  dsimp only
  rw [pack]
  simp only [dif_neg hx,hh,and_self]

theorem stage_recursion (j : ℕ) :
    ∃ h : ℕ, j+1 = h*(h+1)/2 + (pack (residue j)).2.2 + residue (j+1) ∧
      residue (j+1) ≤ h := by
  let z := j+1 - (pack (residue j)).2.2
  have hs := split_spec z
  have hc := every_stage_clears j
  have ht := twice_tri (split z).1
  refine ⟨(split z).1, ?_, hs.2⟩
  change j+1 = _ + _ + (split z).2
  dsimp only [z] at hs ⊢
  dsimp only [z] at ht
  omega

end FactorialPacking

import Mathlib

/-! # Iterating expansion on invariant graph families
A doubling estimate up to mass one half yields a two-sided probability boost.
A strict crossing of the half threshold costs at most one extra step.
-/

namespace FriendlyExpansion
open Set Function

variable {Ω : Type*}

/-- Closed one-step neighborhood in a symmetric relation. -/
def expand (R : Ω → Ω → Prop) (A : Set Ω) : Set Ω := {y | ∃ x∈A, R x y}

private theorem separated {R : Ω → Ω → Prop} (symm : ∀ x y, R x y → R y x)
    {A B : Set Ω} (k : ℕ) (h : B ⊆ ((expand R)^[k] A)ᶜ) : (expand R)^[k] B ⊆ Aᶜ := by
  induction k generalizing A B with
  | zero => exact fun _ hb ha => h hb ha
  | succ k ih =>
    rw [iterate_succ_apply] at h
    have mid := ih (A := expand R A) (B := B) h
    rw [iterate_succ_apply']
    rintro x ⟨y,hy,hyx⟩ hx
    exact mid hy ⟨x,hx,symm _ _ hyx⟩

/-- The lower bound after k iterations is the smaller of one half and 2^k times
the initial mass. Only the families on which the expansion estimate applies need
belong to the admissible class. -/
theorem iterated_lower {N : Set Ω → Set Ω} {mass : Set Ω → ℝ}
    {ok : Set Ω → Prop} (closed : ∀ A, ok A → ok (N A))
    (double : ∀ A, ok A → min (1/2) (2*mass A) ≤ mass (N A))
    {A : Set Ω} (ha : ok A) (k : ℕ) :
    ok (N^[k] A) ∧ min (1/2) (2^k*mass A) ≤ mass (N^[k] A) := by
  induction k with
  | zero => simpa using And.intro ha (min_le_right (1/2:ℝ) (mass A))
  | succ k ih =>
    rw [iterate_succ_apply']
    refine ⟨closed _ ih.1,?_⟩
    apply le_trans _ (double _ ih.1)
    apply le_min (min_le_left _ _)
    rw [pow_succ]
    rcases le_total (1/2:ℝ) (2^k*mass A) with cut|cut
    · rw [min_eq_left cut] at ih
      exact (min_le_left _ _).trans (by linarith [ih.2])
    · rw [min_eq_right cut] at ih
      exact (min_le_right _ _).trans (by linarith [ih.2])

theorem boost {R : Ω → Ω → Prop} {mass : Set Ω → ℝ} {ok : Set Ω → Prop}
    (symm : ∀ x y, R x y → R y x) (mono : Monotone mass)
    (comp : ∀ A, mass Aᶜ=1-mass A)
    (closed : ∀ A, ok A → ok (expand R A)) (compl : ∀ A, ok A → ok Aᶜ)
    (double : ∀ A, ok A → min (1/2) (2*mass A) ≤ mass (expand R A))
    (cross : ∀ A, ok A → 1/2 ≤ mass A → 1/2 < mass (expand R A))
    {A : Set Ω} (ha : ok A) (k : ℕ) {ε : ℝ} (size : 1/2 ≤ 2^k*ε) (start : ε ≤ mass A) :
    1-ε ≤ mass ((expand R)^[k+(k+1)] A) := by
  let N := expand R
  let B := (N^[k+(k+1)] A)ᶜ
  have left := iterated_lower closed double ha k
  have half : 1/2 ≤ mass (N^[k] A) := by
    apply le_trans _ left.2
    exact le_min le_rfl (size.trans (mul_le_mul_of_nonneg_left start (by positivity)))
  have more := cross _ left.1 half
  have full := iterated_lower closed double ha (k+(k+1))
  have right := iterated_lower closed double (compl _ full.1) k
  by_contra! tooSmall
  have far : ε ≤ mass B := by unfold B; rw [comp]; linarith
  have bhalf : 1/2 ≤ mass (N^[k] B) := by
    apply le_trans _ right.2
    exact le_min le_rfl (size.trans (mul_le_mul_of_nonneg_left far (by positivity)))
  have sep : N^[k] B ⊆ (N^[k+1] A)ᶜ := by
    apply separated symm
    unfold B
    rw [iterate_add_apply]
  have upper := mono sep
  rw [comp,iterate_succ_apply'] at upper
  linarith

#print axioms boost
end FriendlyExpansion

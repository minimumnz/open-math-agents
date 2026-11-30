import PreludeBlocks
namespace ThreeFree
open OMA.S_oeis_a370526

theorem scale_strip {g : ℕ} (unit : ¬3 ∣ g) (s : ℕ) : remove3 (g*s)=g*remove3 s := by
  by_cases hs : s=0
  · simp [hs,remove3]
  have hg : g ≠ 0 := fun e => unit (e ▸ dvd_zero _)
  simp only [remove3,padicValNat.mul hg hs,padicValNat.eq_zero_of_not_dvd unit,zero_add]
  exact Nat.mul_div_assoc g pow_padicValNat_dvd

theorem scale_b {g : ℕ} (unit : ¬3 ∣ g) (x y i : ℕ) :
    b (g*x) (g*y) i = g*b x y i := by
  induction i using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k h0 h1 => simp only [b,h0,h1,← Nat.mul_add,scale_strip unit]

theorem scale_follows {g : ℕ} (unit : ¬3 ∣ g) (w : List Letter) (x y : ℕ) :
    follows w (g*x) (g*y) ↔ follows w x y := by
  have mod3 (j : ℕ) : 3 ∣ g*j ↔ 3 ∣ j := by
    rw [Nat.prime_three.dvd_mul]; simp [unit]
  have val (j : ℕ) : padicValNat 3 (g*j)=padicValNat 3 j := by
    by_cases hj : j=0
    · simp [hj]
    · have hg : g ≠ 0 := fun e => unit (e ▸ dvd_zero _)
      rw [padicValNat.mul hg hj,padicValNat.eq_zero_of_not_dvd unit,zero_add]
  induction w generalizing x y with
  | nil => simp only [follows,mod3]
  | cons l w ih =>
    have a : first l.1 (g*x) (g*y)=g*first l.1 x y := by cases l.1 <;> simp [first,Nat.mul_add]
    have z : numerator l.1 (g*x) (g*y)=g*numerator l.1 x y := by
      cases l.1
      · simp [numerator,Nat.mul_add]
      · simp [numerator,Nat.mul_add]; ring
    simp only [follows,← Nat.mul_add,mod3,a,z,val,scale_strip unit,ih]

end ThreeFree

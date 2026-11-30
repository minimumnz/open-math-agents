import CertifiedRange

open Real Finset Filter OMA.S_oeis_a340745
open scoped Topology
namespace AddSquare.Certificate

private def num : ℕ → ℕ
  | 0 => 1
  | k+1 => (k+1)*num k+1

private theorem sum_eq (k : ℕ) : (∑ i ∈ range (k+1), (1:ℝ)/i.factorial) =
    (num k:ℝ)/k.factorial := by
  induction k with
  | zero => simp [num]
  | succ k ih =>
    rw [sum_range_succ, ih, num, Nat.factorial_succ]
    push_cast
    field_simp [Nat.factorial_ne_zero] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem exp_anchor : (eLower:ℝ) ≤ exp 1*scale ∧ exp 1*scale ≤ eLower+1 := by
  let k : ℕ := 159
  let f := k.factorial
  let den := (k+1).factorial*(k+1)
  have est := Real.exp_bound (x := 1) (by norm_num) (n := k+1) (by omega)
  simp only [abs_one,one_pow,one_mul,sum_eq] at est
  change |exp 1-(num k:ℝ)/f| ≤ ((k+1).succ:ℕ) / ((↑((k+1).factorial):ℝ)*↑(k+1)) at est
  have denCast : (den:ℝ) = ((k+1).factorial:ℝ)*(k+1:ℕ) := by dsimp [den]; push_cast; rfl
  rw [← denCast] at est
  have hf : (0:ℝ)<f := by exact_mod_cast Nat.factorial_pos k
  have hd : (0:ℝ)<den := by exact_mod_cast (show 0<den by decide)
  have sp : (0:ℝ)<scale := by exact_mod_cast (show 0<scale by decide)
  obtain ⟨up,low⟩ := abs_sub_le_iff.mp est
  have less : eLower*f*den + (k+1).succ*scale*f ≤ num k*den*scale := by decide
  have more : num k*den*scale + (k+1).succ*scale*f ≤ (eLower+1)*f*den := by decide
  have lo : (eLower:ℝ)*f*den + ((k+1).succ:ℕ)*scale*f ≤ (num k:ℝ)*den*scale := by exact_mod_cast less
  have hi : (num k:ℝ)*den*scale + ((k+1).succ:ℕ)*scale*f ≤ (eLower+1:ℝ)*f*den := by exact_mod_cast more
  have low' : (num k:ℝ)/f - ((k+1).succ:ℕ)/den ≤ exp 1 := by linarith
  have up' : exp 1 ≤ (num k:ℝ)/f + ((k+1).succ:ℕ)/den := by linarith
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right low' sp.le)
    field_simp
    linarith
  · apply le_trans (mul_le_mul_of_nonneg_right up' sp.le)
    field_simp
    linarith
end AddSquare.Certificate
#print axioms AddSquare.Certificate.exp_anchor

/-- The only external numerical input is the interval of width 10^(-240)
for exp(-c), where c is the uniquely specified inverse-orbit limit. -/
theorem AddSquare.Certificate.checked_from_constant {c : ℝ}
    (lim : Tendsto (fun k : ℕ => (k:ℝ)-1/inverseOrbit k+log (inverseOrbit k)) atTop (𝓝 c))
    (alpha : (alphaLower:ℝ) ≤ exp (-c)*scale ∧ exp (-c)*scale ≤ alphaLower+1)
    (n : ℕ) (hn : 2 ≤ n) (hm : n ≤ 10^200) :
    ∃ k : ℕ, IsLeast {j : ℕ | 1 ≤ (step^[j]) (1/(n:ℝ))} k ∧
      (k:ℤ) = ⌈(n:ℝ)+log n+c+1/(2*n)⌉ :=
  checked_range lim alpha exp_anchor n hn hm

#print axioms AddSquare.Certificate.checked_from_constant

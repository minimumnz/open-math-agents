import Analytic

open Real Filter Set OMA.S_oeis_a340745 OMA.R_oeis_a340745_R1
open scoped Topology

namespace AddSquare

def Bad (c : ℝ) (n : ℕ) : Prop :=
  ¬ ∃ k : ℕ, IsLeast {j : ℕ | 1 ≤ (step^[j]) (1 / (n : ℝ))} k ∧
    (k : ℤ) = ⌈(n : ℝ) + log n + c + 1 / (2 * (n : ℝ))⌉

/-- A potential crossing occurs within a shrinking interval about a half integer. -/
theorem half_window {n c h : ℝ} (hn : 2 ≤ n)
    (hl : h < log n + c + 1/(2*n))
    (hu : log n + c + 1/(2*n) ≤ h + 1/(3*n^2)) :
    n + 1/2 - 1/(3*n) ≤ exp (h-c) ∧
    exp (h-c) < n + 1/2 + 1/(4*n-2) := by
  have hp : 0 < n := by linarith
  have h2 : 0 < 2*n := by positivity
  have h4 : 0 < 4*n-2 := by linarith
  have ident : exp (h-c) = n * exp (h-c-log n) := by
    rw [← exp_log hp] at ⊢
    simp only [log_exp]
    rw [← exp_add]; ring_nf
  rw [ident]
  constructor
  · have hlower := Real.add_one_le_exp (h-c-log n)
    calc
      _ = n*(1+1/(2*n)-1/(3*n^2)) := by field_simp <;> ring
      _ ≤ n * exp (h-c-log n) := by apply mul_le_mul_of_nonneg_left _ hp.le; linarith
  · have hex := Real.add_one_le_exp (-(1/(2*n)))
    rw [Real.exp_neg] at hex
    have hden : 0 < 1-1/(2*n) := by
      have : 1/(2*n) < 1 := (div_lt_one h2).mpr (by linarith)
      linarith
    have hprod : 1-1/(2*n) ≤ (exp (1/(2*n)))⁻¹ := by linarith
    have hbound : exp (1/(2*n)) ≤ (1-1/(2*n))⁻¹ := by
      simpa using inv_anti₀ hden hprod
    calc
      _ < n * exp (1/(2*n)) := mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith)) hp
      _ ≤ n * (1-1/(2*n))⁻¹ := mul_le_mul_of_nonneg_left hbound hp.le
      _ = _ := by
        rw [show 1-1/(2*n)=(2*n-1)/(2*n) by field_simp <;> ring, inv_div,
          show 4*n-2=2*(2*n-1) by ring]
        set d : ℝ := 2*n-1 with hd
        have nz : d ≠ 0 := by dsimp [d]; linarith
        field_simp [nz] <;> rw [hd] <;> ring

theorem unit_window {n c h : ℝ} (hn : 2 ≤ n)
    (hl : h < log n + c + 1/(2*n)) (hu : log n + c + 1/(2*n) ≤ h+1/(3*n^2)) :
    n < exp (h-c) ∧ exp (h-c) < n+1 := by
  obtain ⟨a,b⟩ := half_window hn hl hu
  have u : 1/(3*n) < 1/2 := (div_lt_div_iff₀ (by positivity : 0<3*n) (by norm_num : (0:ℝ)<2)).2 (by linarith)
  have v : 1/(4*n-2) < 1/2 := (div_lt_div_iff₀ (by linarith : 0<4*n-2) (by norm_num : (0:ℝ)<2)).2 (by linarith)
  constructor <;> linarith

theorem separated {c : ℝ} {n m : ℕ} {h j : ℤ} (hn : 2 ≤ n) (hnm : n < m)
    (a : (n:ℝ) < exp (h-c)) (b : exp (h-c) < n+1)
    (a' : (m:ℝ) < exp (j-c)) (b' : exp (j-c) < m+1) : 2*n < m := by
  have gap : (n:ℝ)+1 ≤ m := by exact_mod_cast hnm
  have hj : h<j := by
    have := exp_lt_exp.mp (b.trans_le gap |>.trans a')
    exact_mod_cast (show (h:ℝ)<j by linarith)
  have diff : (h:ℝ)+1 ≤ j := by exact_mod_cast hj
  have mult : exp 1 * exp (h-c) ≤ exp (j-c) := by
    rw [← exp_add]; apply exp_le_exp.mpr; linarith
  have hem := Real.exp_one_gt_d9
  have big : (5/2:ℝ)*n < exp 1 * exp (h-c) :=
    mul_lt_mul_of_pos_right (by linarith) (by exact_mod_cast (show 0<n by omega)) |>.trans
      (mul_lt_mul_of_pos_left a (exp_pos 1))
  have nr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have : 2*(n:ℝ) < (m:ℝ) := by linarith
  exact_mod_cast this

/-- All possible exceptions lie close to half-integers in one exponential sequence.
Any two distinct exceptions differ by more than a factor of two. -/
theorem sparse_exceptions : ∃ c : ℝ,
    Tendsto (fun k : ℕ => (k:ℝ)-1/inverseOrbit k+log (inverseOrbit k)) atTop (𝓝 c) ∧
    (∀ n : ℕ, 2 ≤ n → Bad c n → ∃ h : ℤ,
      (n:ℝ)+1/2-1/(3*n) ≤ exp (h-c) ∧ exp (h-c) < n+1/2+1/(4*n-2)) ∧
    ∀ n m : ℕ, 2 ≤ n → n < m → Bad c n → Bad c m → 2*n < m := by
  obtain ⟨c,hc,he⟩ := rounded_formula_error A5A340745.solution
  have cross (n : ℕ) (hn : 2 ≤ n) (bad : Bad c n) : ∃ h : ℤ,
      (h:ℝ) < log n+c+1/(2*n) ∧ log n+c+1/(2*n) ≤ h+1/(3*(n:ℝ)^2) := by
    obtain ⟨k,least,le,win⟩ := he n (by omega)
    have ne : (k:ℤ) ≠ ⌈(n:ℝ)+log n+c+1/(2*n)⌉ := fun eq => bad ⟨k,least,eq⟩
    obtain ⟨l,u⟩ := win (lt_of_le_of_ne le ne)
    refine ⟨(k:ℤ)-n, ?_, ?_⟩ <;> push_cast <;> linarith
  refine ⟨c,hc,?_,?_⟩
  · intro n hn hb
    obtain ⟨h,lo,hi⟩ := cross n hn hb
    exact ⟨h,half_window (by exact_mod_cast hn) lo hi⟩
  · intro n m hn hm bn bm
    obtain ⟨h,lo,hi⟩ := cross n hn bn
    obtain ⟨j,lo',hi'⟩ := cross m (by omega) bm
    have w := unit_window (by exact_mod_cast hn) lo hi
    have w' := unit_window (by exact_mod_cast (show 2 ≤ m by omega)) lo' hi'
    exact separated hn hm w.1 w.2 w'.1 w'.2

end AddSquare

#print axioms AddSquare.sparse_exceptions

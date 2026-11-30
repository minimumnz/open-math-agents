import Moment
namespace ThreeFree
open Finset

def validHeight (v : ℝ × ℝ) : Prop := 0 ≤ v.1 ∧ 0 ≤ v.2
noncomputable def weight (k : ℕ) := (1/3 : ℝ)^(k+1)
noncomputable def direct (k : ℕ) (v : ℝ × ℝ) :=
  (v.2, weight k*(v.1+v.2))
noncomputable def delayed (k : ℕ) (v : ℝ × ℝ) :=
  (v.1+v.2, weight k*(v.1+2*v.2))
noncomputable def average (K : ℕ) (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ) :=
  ∑ k ∈ range K, weight k * (f (direct k v) + f (delayed k v))

theorem weight_pos (k : ℕ) : 0 < weight k := by dsimp [weight]; positivity

private theorem live (k : ℕ) {v : ℝ × ℝ} (hv : validHeight v) :
    validHeight (direct k v) ∧ validHeight (delayed k v) := by
  obtain ⟨hx,hy⟩ := hv
  have := weight_pos k
  constructor <;> constructor <;> dsimp [direct,delayed] <;> positivity

/-- Finite alphabet first moment, allowing every exponent through K. -/
theorem finite_mean {v : ℝ × ℝ} (hv : validHeight v) (K : ℕ) :
    average K height v ≤ (53/56)*height v := by
  have ⟨hx,hy⟩ := hv
  obtain ⟨A,B⟩ := block_first_moment v.1 v.2
  have sumA := A.summable.sum_le_tsum (range K) (fun k _ => by positivity)
  have sumB := B.summable.sum_le_tsum (range K) (fun k _ => by positivity)
  rw [A.tsum_eq] at sumA
  rw [B.tsum_eq] at sumB
  apply le_trans _ (mean_contracts v hx hy)
  change _ ≤ 4*(v.1/2+v.2)+7*(v.1/4+3*v.2/8)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left sumA (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left sumB (by norm_num : (0:ℝ) ≤ 7)))
  unfold average
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun k _ => by dsimp [height,direct,delayed,weight]; ring))

/-- Iterated finite averages bound every nonnegative-cone observable dominated
by the height. No independence assumption about the ordinary integer sizes is used. -/
theorem finite_moment_bound (K t : ℕ) (f : ℝ × ℝ → ℝ) (hf : ∀ v, validHeight v → f v ≤ height v)
    {v : ℝ × ℝ} (hv : validHeight v) :
    ((average K)^[t] f) v ≤ (53/56)^t*height v := by
  induction t generalizing v with
  | zero => simpa using hf v hv
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    unfold average
    calc
      _ ≤ ∑ k ∈ range K, (53/56)^t*(weight k*(height (direct k v)+height (delayed k v))) := by
        apply Finset.sum_le_sum
        intro k _
        have hh := live k hv
        have H := mul_le_mul_of_nonneg_left (add_le_add (ih hh.1) (ih hh.2)) (weight_pos k).le
        refine H.trans_eq ?_
        ring
      _ = (53/56)^t*average K height v := by rw [average,Finset.mul_sum]
      _ ≤ _ := by
        rw [pow_succ,mul_assoc]
        exact mul_le_mul_of_nonneg_left (finite_mean hv K) (by positivity)

noncomputable def threshold (u : ℝ) (v : ℝ × ℝ) : ℝ := if u ≤ height v then u else 0

/-- Finite-word Markov bound on the mass exceeding a given positive height,
in the form threshold times mass at most the first moment. -/
theorem exceptional_mass (K t : ℕ) (u : ℝ) {v : ℝ × ℝ} (hv : validHeight v) :
    ((average K)^[t] (threshold u)) v ≤ (53/56)^t*height v := by
  apply finite_moment_bound _ _ _ _ hv
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  dsimp [threshold,height] at *
  by_cases h : u ≤ 4*x+7*y
  · simp [h]
  · simp [h]; linarith

end ThreeFree

import BSDQuadraticSplineMoment
import BSDLogSplineTail

/-! A signed lower bound for the second Mellin moment. The certified spline
may drop below zero on the last part of the prefix. -/
namespace BSDSignedSplineMoment
open BSDQuadraticSpline BSDLogSplineCertificate BSDLogSplineMoment
open BSDQuadraticSplineMoment BSDSecondIntegral MeasureTheory Set

def band (A B j : ℕ) : ℤ := (if A≤j then 1 else 0) - (if B≤j then 2 else 0)

def Floors (P A B N : ℕ) (a : ℕ → ℤ) := ∀ j<N, (P:ℤ)*band A B j ≤ floorAt P a j

private theorem covers (N : ℕ) {t : ℝ} (h : 1<t) (hn : t≤(N:ℝ)+1) :
    ∃ j<N, (j:ℝ)+1<t ∧ t≤(j:ℝ)+2 := by
  induction N with
  | zero => norm_num at hn; linarith
  | succ N ih =>
    by_cases e : t≤(N:ℝ)+1
    · obtain ⟨j,hj,lo,hi⟩ := ih e
      exact ⟨j,by omega,lo,hi⟩
    · exact ⟨N,by omega,lt_of_not_ge e,by push_cast at hn; linarith⟩

private noncomputable def level (A B : ℕ) (t : ℝ) : ℝ :=
  (if (A:ℝ)+1<t then 1 else 0) - (if (B:ℝ)+1<t then 2 else 0)

private theorem level_on (A B : ℕ) {j : ℕ} {t : ℝ} (jl : (j:ℝ)+1<t) (ju : t≤(j:ℝ)+2) :
    level A B t=(band A B j:ℝ) := by
  have iff_le (a : ℕ) : (a:ℝ)+1<t ↔ a≤j := by
    constructor
    · intro h; by_contra! e
      have he : (j:ℝ)+1≤a := by exact_mod_cast e
      linarith
    · intro h; have he : (a:ℝ)≤j := by exact_mod_cast h
      linarith
  simp [level,band,iff_le]

private theorem before_end {P A B N : ℕ} (hp : 0<P) (a : ℕ → ℤ) (h : Floors P A B N a)
    {t : ℝ} (ht : 1<t) (hn : t≤(N:ℝ)+1) : level A B t≤profile a N (Real.log t) := by
  obtain ⟨j,hj,jl,ju⟩ := covers N ht hn
  have lo : node j≤Real.log t := Real.log_le_log (by positivity) jl.le
  have hi : Real.log t≤node (j+1) := by
    apply Real.log_le_log (by linarith); push_cast; linarith
  rw [level_on A B jl ju,earlier a hj hi]
  apply le_of_mul_le_mul_left (a:=(P:ℝ)) _ (by exact_mod_cast hp)
  exact (show (P:ℝ)*(band A B j:ℝ) ≤ floorAt P a j by exact_mod_cast h j hj).trans (interval_bound P a j lo hi)

private noncomputable def stepExp (k : ℝ) (A : ℕ) := (Ioi ((A:ℝ)+1)).indicator (fun t : ℝ ↦ Real.exp (-k*t))

private theorem step_integrable {k : ℝ} (hk : 0<k) (A : ℕ) : IntegrableOn (stepExp k A) (Ioi 1) :=
  (exp_neg_integrableOn_Ioi 1 hk).indicator measurableSet_Ioi

private theorem step_integral {k : ℝ} (hk : 0<k) (A : ℕ) :
    (∫ t in Ioi (1:ℝ), stepExp k A t) = Real.exp (-k*(A+1))/k := by
  rw [stepExp,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi (by linarith [Nat.cast_nonneg (α:=ℝ) A])),
    integral_exp_mul_Ioi (neg_lt_zero.mpr hk)]
  ring

/-- A unit of positive profile between the two cutoffs pays for a negative
unit beyond the second cutoff and the signed endpoint derivatives. -/
theorem prefix_lower {P A B N L : ℕ} (hp : 0<P) (hab : A<B) (hbn : B<N)
    (a : ℕ → ℤ) (h : Floors P A B N a)
    (cost : let r := BSDQuadraticSpline.run P a N; 2*max 0 (-r.linear)+max 0 (-r.mass) ≤ (P:ℤ)*L)
    {k : ℝ} (hk : 0<k) :
    (Real.exp (-k*(A+1))-2*Real.exp (-k*(B+1)))/k -
      L*(Real.exp (-(k*(N+1)))/((N+1)*k^2)) ≤
        ∑ j ∈ Finset.range N, (a j:ℝ)*J (k*(j+1:ℝ)) := by
  have hm : (1:ℝ)≤N+1 := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have an : (A:ℝ)+1<N+1 := by exact_mod_cast Nat.succ_lt_succ (hab.trans hbn)
  have bn : (B:ℝ)+1<N+1 := by exact_mod_cast Nat.succ_lt_succ hbn
  have hz := before_end hp a h (lt_of_le_of_lt (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) B)) bn) le_rfl
  have hz' : (-1:ℝ)≤profile a N (node N) := by
    simp only [level,if_pos an,if_pos bn] at hz
    norm_num at hz; exact hz
  let f := fun t : ℝ ↦ stepExp k A t - 2*stepExp k B t - (L:ℝ)*ramp k (N+1) t
  have low : (∫ t in Ioi (1:ℝ), f t) ≤ ∫ t in Ioi (1:ℝ), Real.exp (-k*t)*profile a N (Real.log t) := by
    apply setIntegral_mono_on (((step_integrable hk A).sub ((step_integrable hk B).const_mul 2)).sub
      ((integrable_ramp hk hm).const_mul _)) (profile_integrable a N hk) measurableSet_Ioi
    intro t ht
    have closed : f t=Real.exp (-k*t)*(level A B t - L*max 0 (t/(N+1)-1)) := by
      dsimp [f,level,stepExp,ramp]; simp only [indicator_apply,mem_Ioi]
      split_ifs <;> ring
    change f t ≤ _
    rw [closed]; apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    by_cases e : t≤(N:ℝ)+1
    · rw [max_eq_left (sub_nonpos.mpr ((div_le_one (by positivity)).mpr e)),mul_zero,sub_zero]
      exact before_end hp a h ht e
    · have et := lt_of_not_ge e
      rw [max_eq_right (sub_nonneg.mpr ((one_le_div (by positivity)).mpr et.le))]
      simp only [level,if_pos (an.trans et),if_pos (bn.trans et)]
      norm_num only
      exact beyond_floor hp a N hz' cost et.le
  rw [profile_integral a N hk] at low
  dsimp only [f] at low
  have hi : IntegrableOn (fun t ↦ stepExp k A t-2*stepExp k B t) (Ioi 1) :=
    (step_integrable hk A).sub ((step_integrable hk B).const_mul 2)
  rw [integral_sub hi
    ((integrable_ramp hk hm).const_mul (L:ℝ)),integral_sub (step_integrable hk A) ((step_integrable hk B).const_mul 2),
    integral_const_mul,integral_const_mul,step_integral hk,step_integral hk,ramp_integral hk hm] at low
  convert low using 1; ring

end BSDSignedSplineMoment

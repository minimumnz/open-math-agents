import BSDMellinVariation

/-! A two-cut sign chart controls zeros of the completed Mellin transform on the entire
real axis, by factoring the fourth-order differential operator and applying Rolle's theorem. -/

namespace BSDRealZeros
noncomputable section
open BSDMellinVariation Set Complex Polynomial

def HasZeros (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ z : Fin n → ℝ, StrictMono z ∧ ∀ i, f (z i) = 0

theorem weighted_rolle {n : ℕ} {f g : ℝ → ℝ} (a : ℝ)
    (h : ∀ x, HasDerivAt f (g x + a*f x) x) (hz : HasZeros (n+1) f) : HasZeros n g := by
  obtain ⟨z,hm,hz⟩ := hz
  let F (x : ℝ) := Real.exp (-a*x) * f x
  have hd (x : ℝ) : HasDerivAt F (Real.exp (-a*x) * g x) x := by
    apply (((hasDerivAt_id x).const_mul (-a)).exp.mul (h x)).congr_deriv
    simp only [id_eq,mul_one]
    ring
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hgap (i : Fin n) : ∃ t ∈ Ioo (z i.castSucc) (z i.succ), g t = 0 := by
    obtain ⟨t,ht,ht'⟩ := exists_deriv_eq_zero (hm (Fin.castSucc_lt_succ (i:=i))) hf.continuousOn
      (show F (z i.castSucc) = F (z i.succ) by simp [F,hz])
    rw [(hd t).deriv] at ht'
    exact ⟨t,ht,(mul_eq_zero.mp ht').resolve_left (Real.exp_pos _).ne'⟩
  choose t ht hzero using hgap
  refine ⟨t,fun i j hij ↦ ?_,hzero⟩
  have hle : i.succ ≤ j.castSucc := by change i.val+1 ≤ j.val; exact hij
  exact (ht i).2.trans ((hm.monotone hle).trans_lt (ht j).1)

def jet (K : Kernel 0) (n : ℕ) (s : ℝ) : ℝ := (iteratedDeriv n K.completed (s:ℂ)).re

private theorem jet_derivative (K : Kernel 0) (n : ℕ) (s : ℝ) :
    HasDerivAt (jet K n) (jet K (n+1) s) s := by
  have hd : Differentiable ℂ (iteratedDeriv n K.completed) :=
    (K.entire.contDiff (n:=⊤)).differentiable_iteratedDeriv n (by simp)
  change HasDerivAt (fun x : ℝ ↦ (iteratedDeriv n K.completed (x:ℂ)).re) _ s
  simpa only [jet,iteratedDeriv_succ] using (hd (s:ℂ)).hasDerivAt.real_of_complex

private def quad (a b : ℝ) : Polynomial ℝ := (X-C (a^2))*(X-C (b^2))

private theorem quad_pos (K : Kernel 0) (a b : ℝ)
    (hn : ∀ t > 1, 0 ≤ K.theta t * (((Real.log t)^2-a^2)*((Real.log t)^2-b^2)))
    (hp : ∃ t > 1, 0 < K.theta t * (((Real.log t)^2-a^2)*((Real.log t)^2-b^2))) (s : ℝ) :
    0 < jet K 4 s - (a^2+b^2)*jet K 2 s + (a^2*b^2)*jet K 0 s := by
  have he (t : ℝ) : K.chart (quad a b) t =
      K.theta t * (((Real.log t)^2-a^2)*((Real.log t)^2-b^2)) := by
    simp [Kernel.chart,Kernel.weight,quad]
  have H := K.real_derivative_sum_pos (quad a b) (by simpa only [he] using hn)
    (by simpa only [he] using hp) s
  have hdeg : (quad a b).natDegree = 2 := by
    rw [quad,natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),natDegree_X_sub_C,natDegree_X_sub_C]
  have hq : quad a b = X^2 - C (a^2+b^2)*X + C (a^2*b^2) := by
    simp only [quad,map_add,map_mul]; ring
  rw [hdeg] at H
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hq,coeff_add,coeff_sub,
    coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at H
  change 0 < jet K 4 s - (a^2+b^2)*jet K 2 s + (a^2*b^2)*jet K 0 s
  norm_num [jet] at H ⊢
  linarith

/-- Five distinct real zeros are impossible under a two-cut chart. -/
theorem no_five_real_zeros (K : Kernel 0) (a b : ℝ)
    (hn : ∀ t > 1, 0 ≤ K.theta t * (((Real.log t)^2-a^2)*((Real.log t)^2-b^2)))
    (hp : ∃ t > 1, 0 < K.theta t * (((Real.log t)^2-a^2)*((Real.log t)^2-b^2))) :
    ¬ HasZeros 5 (fun s ↦ (K.completed (s:ℂ)).re) := by
  let J := jet K
  let f (s : ℝ) := J 1 s - a*J 0 s
  let g (s : ℝ) := J 2 s - a^2*J 0 s
  let h (s : ℝ) := J 3 s - a^2*J 1 s - b*g s
  let k (s : ℝ) := J 4 s - (a^2+b^2)*J 2 s + (a^2*b^2)*J 0 s
  have dJ (n : ℕ) (s : ℝ) := jet_derivative K n s
  have d0 (s : ℝ) : HasDerivAt (J 0) (f s+a*J 0 s) s := by
    apply (dJ 0 s).congr_deriv
    simp [f,J]
  have df (s : ℝ) : HasDerivAt f (g s+(-a)*f s) s := by
    apply ((dJ 1 s).sub ((dJ 0 s).const_mul a)).congr_deriv
    dsimp only [f,g,J,Nat.reduceAdd]
    ring
  have dg (s : ℝ) : HasDerivAt g (h s+b*g s) s := by
    apply ((dJ 2 s).sub ((dJ 0 s).const_mul (a^2))).congr_deriv
    dsimp only [g,h,J,Nat.reduceAdd]
    ring
  have dh (s : ℝ) : HasDerivAt h (k s+(-b)*h s) s := by
    apply (((dJ 3 s).sub ((dJ 1 s).const_mul (a^2))).sub ((dg s).const_mul b)).congr_deriv
    dsimp only [h,k,g,J,Nat.reduceAdd]
    ring
  intro hz
  have h0 : HasZeros 5 (J 0) := by
    change HasZeros 5 (fun s : ℝ ↦ (iteratedDeriv 0 K.completed (s:ℂ)).re)
    simpa using hz
  obtain ⟨z,_,hz⟩ := weighted_rolle (n:=1) (-b) dh
    (weighted_rolle (n:=2) b dg (weighted_rolle (n:=3) (-a) df (weighted_rolle (n:=4) a d0 h0)))
  exact (quad_pos K a b hn hp (z 0)).ne' (hz 0)

end
end BSDRealZeros

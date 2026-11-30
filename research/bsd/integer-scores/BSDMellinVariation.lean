import BSDCongruentContinuation

/-! Central derivatives and bounds on their vanishing order from signs of a real weight-two
Mellin kernel. Parity zero denotes root number +1 and parity one denotes root number -1. -/

namespace BSDMellinVariation
noncomputable section
open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology

structure Kernel (p : ℕ) where
  theta : ℝ → ℝ
  continuousOn : ContinuousOn theta (Ioi 0)
  rapid (r : ℝ) : (fun t ↦ (theta t : ℂ)) =O[atTop] fun t : ℝ ↦ t ^ r
  inversion (x : ℝ) (hx : 0 < x) : theta (1/x) = (-1)^p * x^2 * theta x

namespace Kernel
variable {p : ℕ} (K : Kernel p)

def completed := mellin (fun t : ℝ ↦ (K.theta t : ℂ))
def weight (n : ℕ) (t : ℝ) := K.theta t * (Real.log t)^n

private def pair : WeakFEPair ℂ where
  f t := K.theta t
  g t := K.theta t
  k := 2
  ε := (-1)^p
  f₀ := 0
  g₀ := 0
  hf_int := (continuous_ofReal.comp_continuousOn K.continuousOn).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuous_ofReal.comp_continuousOn K.continuousOn).locallyIntegrableOn measurableSet_Ioi
  hk := two_pos
  hε := by simp
  h_feq := by
    intro x hx
    simpa using congrArg (fun t : ℝ ↦ (t:ℂ)) (K.inversion x hx)
  hf_top r := by simpa using K.rapid r
  hg_top r := by simpa using K.rapid r

private theorem strong : IsStrongFEPair K.pair := ⟨rfl,rfl⟩

theorem entire : Differentiable ℂ K.completed := by
  change Differentiable ℂ (mellin K.pair.f)
  rw [← K.strong.Λ_eq]
  exact K.strong.differentiable_Λ

private def integrand (n : ℕ) (t : ℝ) := (K.weight n t : ℂ)

private theorem zero_integrand : K.integrand 0 = fun t ↦ (K.theta t : ℂ) := by
  funext t
  simp [integrand,weight]

private theorem succ_integrand (n : ℕ) :
    K.integrand (n+1) = fun t ↦ Real.log t • K.integrand n t := by
  funext t
  simp [integrand,weight,pow_succ,Complex.real_smul]
  ring

private theorem weight_continuous (n : ℕ) : ContinuousOn (K.weight n) (Ioi 0) :=
  K.continuousOn.mul ((Real.continuousOn_log.mono fun _ h ↦ ne_of_gt h).pow n)

private theorem integrand_local (n : ℕ) : LocallyIntegrableOn (K.integrand n) (Ioi 0) :=
  (continuous_ofReal.comp_continuousOn (K.weight_continuous n)).locallyIntegrableOn measurableSet_Ioi

private theorem rapid_top (n : ℕ) (b : ℝ) : K.integrand n =O[atTop] (fun t : ℝ ↦ t ^ (-b)) := by
  induction n generalizing b with
  | zero => rw [zero_integrand]; exact K.rapid (-b)
  | succ n ih =>
    rw [succ_integrand]
    exact isBigO_rpow_top_log_smul (a:=b+1) (by linarith) (ih _)

private theorem rapid_zero (n : ℕ) (b : ℝ) : K.integrand n =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-b)) := by
  induction n generalizing b with
  | zero => rw [zero_integrand]; exact K.strong.hf_zero (-b)
  | succ n ih =>
    rw [succ_integrand]
    exact isBigO_rpow_zero_log_smul (a:=b-1) (by linarith) (ih _)

theorem derivatives (n : ℕ) : iteratedDeriv n K.completed = mellin (K.integrand n) := by
  induction n with
  | zero => simp [completed,zero_integrand]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,succ_integrand]
    funext s
    exact (mellin_hasDerivAt_of_isBigO_rpow (K.integrand_local n)
      (K.rapid_top n (s.re+1)) (by linarith) (K.rapid_zero n (s.re-1)) (by linarith)).2.deriv

theorem integrable_weight (n : ℕ) : IntegrableOn (K.weight n) (Ioi 0) := by
  have hi := mellinConvergent_of_isBigO_rpow (s:=(1:ℂ)) (K.integrand_local n)
    (K.rapid_top n 2) (by norm_num) (K.rapid_zero n 0) (by norm_num)
  simp only [MellinConvergent,sub_self,Complex.cpow_zero,one_smul] at hi
  simpa only [IntegrableOn,integrand,RCLike.re_to_complex,Complex.ofReal_re] using hi.re

theorem central_derivative (j : ℕ) :
    iteratedDeriv (p+2*j) K.completed 1 = ((2 * ∫ t in Ioi (1:ℝ), K.weight (p+2*j) t : ℝ):ℂ) := by
  rw [K.derivatives]
  simp only [mellin,sub_self,Complex.cpow_zero,one_smul,integrand,integral_complex_ofReal]
  congr 1
  apply OMACM2.cm2H_integral_Ioi_eq_two_mul (K.integrable_weight _)
  intro x hx
  simp only [weight]
  rw [K.inversion x hx,one_div,Real.log_inv]
  rw [show -Real.log x = (-1)*Real.log x by ring,mul_pow]
  have hs : (-1:ℝ)^p * (-1:ℝ)^(p+2*j)=1 := by
    rw [← pow_add,show p+(p+2*j) = 2*(p+j) by omega,pow_mul]
    norm_num
  linear_combination x^2 * K.theta x * (Real.log x)^(p+2*j) * hs

/-- Weight the kernel by a polynomial in log² and the power fixed by the root number. -/
def chart (P : Polynomial ℝ) (t : ℝ) := K.weight p t * P.eval ((Real.log t)^2)

private theorem chart_expansion (P : Polynomial ℝ) :
    K.chart P = fun t ↦ ∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * K.weight (p+2*j) t := by
  funext t
  rw [chart,Polynomial.eval_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [weight,pow_add,pow_mul]
  ring

private theorem chart_continuous (P : Polynomial ℝ) : ContinuousOn (K.chart P) (Ioi 0) := by
  apply (K.weight_continuous p).mul
  exact P.continuous.comp_continuousOn ((Real.continuousOn_log.mono fun _ h ↦ ne_of_gt h).pow 2)

private theorem chart_term_integrable (P : Polynomial ℝ) (j : ℕ) :
    IntegrableOn (fun t ↦ P.coeff j * K.weight (p+2*j) t) (Ioi 1) :=
  ((K.integrable_weight _).mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _

theorem chart_integral (P : Polynomial ℝ) :
    ∫ t in Ioi (1:ℝ), K.chart P t =
      ∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * ∫ t in Ioi (1:ℝ), K.weight (p+2*j) t := by
  rw [K.chart_expansion,integral_finsetSum _ (fun i _ ↦ K.chart_term_integrable P i)]
  simp only [integral_const_mul]

/-- A single sign chart bounds the central order, including exclusion of infinite order. -/
theorem order_le_of_chart (P : Polynomial ℝ) (hn : ∀ t > 1, 0 ≤ K.chart P t)
    (hp : ∃ t > 1, 0 < K.chart P t) :
    analyticOrderAt K.completed 1 ≤ (↑(p+2*P.natDegree) : ℕ∞) := by
  by_contra! h
  have H : (↑(p+2*P.natDegree+1) : ℕ∞) ≤ analyticOrderAt K.completed 1 := by
    rw [Nat.cast_add_one]
    exact ENat.natCast_add_one_le_iff.mpr h
  have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (K.entire.analyticAt 1)).mp H
  have hI : ∫ t in Ioi (1:ℝ), K.chart P t = 0 := by
    rw [K.chart_integral]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hD := hz (p+2*j) (by omega)
    rw [K.central_derivative] at hD
    have hm := Complex.ofReal_eq_zero.mp hD
    simp [show (∫ t in Ioi (1:ℝ), K.weight (p+2*j) t)=0 by linarith]
  have hi : IntegrableOn (K.chart P) (Ioi 1) := by
    rw [K.chart_expansion]
    exact integrable_finsetSum _ (fun i _ ↦ K.chart_term_integrable P i)
  have hae : 0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] K.chart P :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hn)
  have haez := (setIntegral_eq_zero_iff_of_nonneg_ae hae hi).mp hI
  have hzero := Measure.eqOn_open_of_ae_eq haez isOpen_Ioi
    ((K.chart_continuous P).mono (Ioi_subset_Ioi zero_le_one)) continuousOn_const
  obtain ⟨t,ht,htp⟩ := hp
  exact htp.ne' (hzero ht)

/-- If the sign of the kernel agrees with the signs from d cuts on the positive half-line,
the central order is at most p + 2d. Multiplying by a real constant allows either orientation. -/
theorem order_le_of_cuts {d : ℕ} (cut : Fin d → ℝ) (a : ℝ)
    (h : ∀ t > 1, 0 ≤ K.theta t * (a * ∏ i, ((Real.log t)^2 - (Real.log (cut i))^2)))
    (h' : ∃ t > 1, 0 < K.theta t * (a * ∏ i, ((Real.log t)^2 - (Real.log (cut i))^2))) :
    analyticOrderAt K.completed 1 ≤ (↑(p+2*d) : ℕ∞) := by
  let Q (i : Fin d) := Polynomial.X - Polynomial.C ((Real.log (cut i))^2)
  let P := Polynomial.C a * ∏ i, Q i
  have he (t : ℝ) : K.chart P t = (Real.log t)^p *
      (K.theta t * (a * ∏ i, ((Real.log t)^2 - (Real.log (cut i))^2))) := by
    simp [chart,weight,P,Q,Polynomial.eval_prod]
    ring
  obtain ⟨t,ht,hp⟩ := h'
  have hP := K.order_le_of_chart P (fun x hx ↦ by
    rw [he]; exact mul_nonneg (pow_nonneg (Real.log_pos hx).le _) (h x hx))
    ⟨t,ht,by rw [he]; exact mul_pos (pow_pos (Real.log_pos ht) _) hp⟩
  have hdeg : P.natDegree ≤ d := by
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply (Polynomial.natDegree_prod_le _ _).trans
    simp only [Q,Polynomial.natDegree_X_sub_C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact_mod_cast le_rfl
  exact hP.trans (by exact_mod_cast (show p+2*P.natDegree ≤ p+2*d by omega))

/-- Central order exceeding the degree bound forces the weighted kernel to take both signs
unless it vanishes everywhere above the symmetry point. -/
theorem both_signs_of_order_gt (P : Polynomial ℝ)
    (h : (↑(p+2*P.natDegree) : ℕ∞) < analyticOrderAt K.completed 1)
    (hw : ∃ t > 1, K.chart P t ≠ 0) :
    (∃ u > 1, K.chart P u < 0) ∧ (∃ v > 1, 0 < K.chart P v) := by
  obtain ⟨t,ht,hw⟩ := hw
  constructor
  · by_contra! hn
    exact (not_le_of_gt h) (K.order_le_of_chart P hn ⟨t,ht,lt_of_le_of_ne (hn t ht) hw.symm⟩)
  · by_contra! hn
    have hneg (x : ℝ) : K.chart (-P) x = -(K.chart P x) := by simp [chart]
    have H := K.order_le_of_chart (-P) (fun x hx ↦ by rw [hneg]; exact neg_nonneg.mpr (hn x hx))
      ⟨t,ht,by rw [hneg]; exact neg_pos.mpr (lt_of_le_of_ne (hn t ht) hw)⟩
    exact (not_le_of_gt h) (by simpa using H)

private theorem real_derivative (n : ℕ) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t^(s-1) * K.weight n t) (Ioi 0) ∧
    (iteratedDeriv n K.completed (s:ℂ)).re =
      ∫ t in Ioi (0:ℝ), t^(s-1) * K.weight n t := by
  have hi := mellinConvergent_of_isBigO_rpow (s:=(s:ℂ)) (K.integrand_local n)
    (K.rapid_top n (s+1)) (by simp) (K.rapid_zero n (s-1)) (by simp)
  have he : (fun t : ℝ ↦ (t:ℂ)^((s:ℂ)-1) • K.integrand n t) =ᵐ[volume.restrict (Ioi 0)]
      fun t : ℝ ↦ ((t^(s-1) * K.weight n t : ℝ):ℂ) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact ae_of_all _ fun t ht ↦ by
      change (t:ℂ)^((s:ℂ)-1) * (K.weight n t:ℂ) = ((t^(s-1) * K.weight n t : ℝ):ℂ)
      rw [Complex.ofReal_mul,Complex.ofReal_cpow (le_of_lt ht)]
      push_cast
      rfl
  have hi' := hi.congr he
  constructor
  · simpa only [IntegrableOn,RCLike.re_to_complex,Complex.ofReal_re] using hi'.re
  · rw [K.derivatives,mellin,integral_congr_ae he,integral_complex_ofReal,Complex.ofReal_re]

private theorem chart_inversion (P : Polynomial ℝ) (x : ℝ) (hx : 0 < x) :
    K.chart P (1/x) = x^2 * K.chart P x := by
  simp only [chart,weight]
  rw [K.inversion x hx,one_div,Real.log_inv,neg_sq,show -Real.log x = (-1)*Real.log x by ring,mul_pow]
  have hs : (-1:ℝ)^p * (-1:ℝ)^p = 1 := by rw [← pow_two,← pow_mul,pow_mul']; norm_num
  linear_combination x^2 * K.theta x * (Real.log x)^p * P.eval ((Real.log x)^2) * hs

/-- The same chart gives a strictly positive linear combination of actual derivatives at
every real argument of the completed function. -/
theorem real_derivative_sum_pos (P : Polynomial ℝ) (hn : ∀ t > 1, 0 ≤ K.chart P t)
    (hp : ∃ t > 1, 0 < K.chart P t) (s : ℝ) :
    0 < ∑ j ∈ Finset.range (P.natDegree+1),
      P.coeff j * (iteratedDeriv (p+2*j) K.completed (s:ℂ)).re := by
  let F (t : ℝ) := t^(s-1) * K.chart P t
  have hs : F = fun t ↦ ∑ j ∈ Finset.range (P.natDegree+1),
      P.coeff j * (t^(s-1)*K.weight (p+2*j) t) := by
    funext t
    simp only [F,K.chart_expansion,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hterm (j : ℕ) := ((K.real_derivative (p+2*j) s).1).const_mul (P.coeff j)
  have hi : IntegrableOn F (Ioi 0) := by
    rw [hs]
    exact integrable_finsetSum _ (fun j _ ↦ hterm j)
  have he : ∫ t in Ioi (0:ℝ), F t =
      ∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * (iteratedDeriv (p+2*j) K.completed (s:ℂ)).re := by
    rw [hs,integral_finsetSum _ (fun j _ ↦ hterm j)]
    simp only [integral_const_mul,(K.real_derivative _ s).2]
  have hn' : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] F := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [volume.ae_ne (1:ℝ)] with x hx hx0
    apply mul_nonneg (Real.rpow_nonneg (le_of_lt hx0) _)
    rcases lt_or_gt_of_ne hx with h | h
    · have hinv : 1 < 1 / x := (lt_div_iff₀ hx0).mpr (by linarith)
      have H := hn _ hinv
      rw [K.chart_inversion _ x hx0] at H
      exact nonneg_of_mul_nonneg_right H (sq_pos_of_pos hx0)
    · exact hn x h
  rw [← he]
  apply lt_of_le_of_ne (integral_nonneg_of_ae hn')
  intro hz
  have hzero := (setIntegral_eq_zero_iff_of_nonneg_ae hn' hi).mp hz.symm
  have hc : ContinuousOn F (Ioi 0) := by
    apply ContinuousOn.mul _ (K.chart_continuous P)
    exact continuousOn_of_forall_continuousAt fun x hx ↦ Real.continuousAt_rpow_const x _ (.inl (ne_of_gt hx))
  obtain ⟨x,hx,hpos⟩ := hp
  have hx0 := zero_lt_one.trans hx
  have hF : 0 < F x := mul_pos (Real.rpow_pos_of_pos hx0 _) hpos
  exact hF.ne' (Measure.eqOn_open_of_ae_eq hzero isOpen_Ioi hc continuousOn_const hx0)

/-- A positive weight that preserves every sign of the kernel and its inversion law. -/
def logWeighted : Kernel p where
  theta t := K.theta t * (1 + (Real.log t)^2)
  continuousOn := K.continuousOn.mul (continuousOn_const.add
    ((Real.continuousOn_log.mono fun _ h ↦ ne_of_gt h).pow 2))
  rapid r := by
    have htop := (K.rapid r).add (by simpa only [neg_neg] using K.rapid_top 2 (-r))
    apply htop.congr_left
    intro t
    simp [integrand,weight,mul_add]
  inversion x hx := by rw [K.inversion x hx,one_div,Real.log_inv,neg_sq]; ring

theorem logWeighted_sign (t : ℝ) :
    SignType.sign (K.logWeighted.theta t) = SignType.sign (K.theta t) := by
  simp [logWeighted,sign_mul,sign_pos (by positivity : 0 < 1+(Real.log t)^2)]

theorem logWeighted_derivative (n : ℕ) (s : ℂ) :
    iteratedDeriv n K.logWeighted.completed s =
      iteratedDeriv n K.completed s + iteratedDeriv (n+2) K.completed s := by
  have hm (j : ℕ) : MellinConvergent (K.integrand j) s :=
    mellinConvergent_of_isBigO_rpow (K.integrand_local j) (K.rapid_top j (s.re+1))
      (by linarith) (K.rapid_zero j (s.re-1)) (by linarith)
  have he : K.logWeighted.integrand n = fun t ↦ K.integrand n t + K.integrand (n+2) t := by
    funext t
    simp only [integrand,weight,logWeighted,pow_add,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_one,Complex.ofReal_pow]
    ring
  rw [K.logWeighted.derivatives,K.derivatives,K.derivatives,he]
  exact (hasMellin_add (hm n) (hm (n+2))).2

/-- Sign information alone cannot give the corresponding lower bound. At any zero of order
r+2 the positive weight changes the exact order to r. -/
theorem logWeighted_order {r : ℕ} {s : ℂ} (h : analyticOrderAt K.completed s = (↑(r+2):ℕ∞)) :
    analyticOrderAt K.logWeighted.completed s = (r:ℕ∞) := by
  obtain ⟨hz,hn⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (K.entire.analyticAt s)).mp h
  apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (K.logWeighted.entire.analyticAt s)).mpr
  constructor
  · intro j hj
    rw [K.logWeighted_derivative,hz j (by omega),hz (j+2) (by omega),add_zero]
  · rw [K.logWeighted_derivative,hz r (by omega),zero_add]
    exact hn

end Kernel
end
end BSDMellinVariation

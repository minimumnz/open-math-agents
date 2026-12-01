import BSDFermatSignedCriterion

/-! The first nonzero derivative of the Hasse–Weil continuation, including
the scale factor removed by completion. -/
namespace BSDSignedLeadingDerivative
open BSDSignedMellinModel BSDFirstMellinMoment
open WeierstrassCurve.Affine

/-- Leibniz's rule leaves a single term at the order of vanishing. -/
theorem canonical {E : WeierstrassCurve.Affine ℚ} {p i : ℕ} (M : Model E p)
    (h : meromorphicOrderAt M.canonical 1=((p+2*i:ℕ):WithTop ℤ)) :
    iteratedDeriv (p+2*i) M.canonical 1=((2*M.scale*moment M i:ℝ):ℂ) := by
  let n := p+2*i
  have hC := M.kernel.entire.analyticAt 1
  rw [M.order_eq _ M.continuation,hC.meromorphicOrderAt_eq] at h
  have hA : analyticOrderAt M.kernel.completed 1=(n:ℕ) := by
    change _= ((n:ℕ):WithTop ℤ) at h
    generalize he : analyticOrderAt M.kernel.completed 1=e at h ⊢
    cases e using ENat.recTopCoe with
    | top => simp at h
    | coe j => simpa using h
  have vanish := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hC).mp hA).1
  have u : Differentiable ℂ M.unitFactor :=
    (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr M.scale_pos.ne'))).mul
      Complex.differentiable_one_div_Gamma
  change iteratedDeriv n (M.kernel.completed*M.unitFactor) 1=_
  rw [iteratedDeriv_mul hC.contDiffAt (u.analyticAt 1).contDiffAt,Finset.sum_eq_single n]
  · simp only [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,iteratedDeriv_zero]
    have der : iteratedDeriv n M.kernel.completed 1=((2*moment M i:ℝ):ℂ) := M.kernel.central_derivative i
    rw [der]; simp [Model.unitFactor]; ring
  · intro j hj ne
    have lt := Finset.mem_range.mp hj
    rw [vanish j (by omega),mul_zero,zero_mul]
  · simp

open BSDFermatSecondOrderTest BSDFermatTwistParity BSDFermatTwistTheta BSDFermatTwistCoefficients in
/-- A signed moment margin and exact central vanishing bound the actual
second derivative of an entire continuation from below by one quarter. -/
theorem fermat {D : ℤ} (h4 : D%4=1) (sf : Squarefree D.natAbs) (ha : Away D.natAbs)
    (h3 : D.natAbs%3=1) (central : BSDFermatCentralTest.score D.natAbs=0)
    (margin : 1/8 ≤ scale D.natAbs * second D.natAbs) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ HasseWeil.HasMeromorphicContinuation (E D) L ∧
      iteratedDeriv 2 L 1=((2*scale D.natAbs*second D.natAbs:ℝ):ℂ) ∧
      1/4 ≤ (iteratedDeriv 2 L 1).re := by
  obtain ⟨M,hm⟩ := BSDFermatMinus31Order.signed_model h4 sf ha 0 (by simp [BSDFermatTwistTransform.sign,h3])
  have ne : second D.natAbs≠0 := by intro e; rw [e,mul_zero] at margin; norm_num at margin
  have ord := (order_two_iff h4 sf ha h3 M.continuation).mpr ⟨central,ne⟩
  have eq := canonical (i:=1) M (by simpa using ord)
  have hc : coefficient (E D)=fun n ↦ (c D.natAbs n:ℝ) := by
    funext n; exact congrArg (Int.cast : ℤ → ℝ) (coeff h4 sf ha n)
  have val : moment M 1=second D.natAbs := by
    change (∫ t in Set.Ioi (1:ℝ), series (coefficient (E D)) M.scale t*(Real.log t)^2)=_
    rw [hc,hm]; rfl
  have u : Differentiable ℂ M.unitFactor :=
    (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr M.scale_pos.ne'))).mul
      Complex.differentiable_one_div_Gamma
  rw [hm,val] at eq
  refine ⟨M.canonical,M.kernel.entire.mul u,M.continuation,eq,?_⟩
  change 1/4 ≤ (iteratedDeriv (0+2*1) M.canonical 1).re
  rw [eq,Complex.ofReal_re]; linarith

end BSDSignedLeadingDerivative

import BSDTunnellConclusion
import BSDMarkedPartners
import BSDPrimitiveModels

/-! Analytic rank zero under rational changes and marked two-isogenies.
For the congruent-number isogeny family, the nonexceptional CM invariant
287496 admits an explicit description over the rationals. -/
namespace BSDRankZeroIsogenyClass
open WeierstrassCurve WeierstrassCurve.Affine BSDRankSampling BSDTwoIsogenyMap BSDGoodTraces

def RankZero (E : Affine ℚ) : Prop :=
  ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    Module.finrank ℤ E.Point = 0

theorem congruent {n : ℕ} (hn : Squarefree n) : RankZero (congruentCurve n) := by
  intro L hL h0
  obtain ⟨F,hF,hRank⟩ := BSDTunnellConclusion.weakBSD_of_analytic_rank_zero hn L hL h0
  have h := meromorphicOrderAt_congr (hF.unique hL 1)
  rw [hRank,h0] at h
  simpa using h

/-- The rational rank and the central orders of the Hasse–Weil continuations. -/
noncomputable def rankAndOrders (E : Affine ℚ) : ℕ × Set (WithTop ℤ) :=
  (Module.finrank ℤ E.Point, {k | ∃ L : ℂ → ℂ,
     HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = k})

theorem weakBSD_iff_of_rankAndOrders {E F : Affine ℚ} (h : rankAndOrders E = rankAndOrders F) :
    NumberField.WeakBSD E ↔ NumberField.WeakBSD F := by
  change (↑(rankAndOrders E).1 ∈ (rankAndOrders E).2) ↔ (↑(rankAndOrders F).1 ∈ (rankAndOrders F).2)
  rw [h]

theorem change (E : Affine ℚ) [E.IsElliptic] (D : VariableChange ℚ) :
    rankAndOrders (D • E) = rankAndOrders E := by
  refine Prod.ext (Point.equivVariableChange E D).toIntLinearEquiv.finrank_eq ?_
  have e : (D • E).LSeries = E.LSeries := by
    unfold WeierstrassCurve.LSeries
    rw [BSDModelInvariance.LFunction_change]
  ext k
  constructor
  · rintro ⟨L,hL,ho⟩
    exact ⟨L,⟨hL.1,fun s hs ↦ (hL.2 s hs).trans (congrFun e s)⟩,ho⟩
  · rintro ⟨L,hL,ho⟩
    exact ⟨L,⟨hL.1,fun s hs ↦ (hL.2 s hs).trans (congrFun e s).symm⟩,ho⟩

theorem integral_two_isogeny (a b : ℤ) [(M (a:ℚ) (b:ℚ)).IsElliptic]
    [(Dual (a:ℚ) (b:ℚ)).IsElliptic] :
    rankAndOrders (Dual (a:ℚ) (b:ℚ)) = rankAndOrders (M (a:ℚ) (b:ℚ)) := by
  classical
  refine Prod.ext (rank_eq (a:ℚ) (b:ℚ)).symm ?_
  have fin : {v | ¬ BSDFiniteEuler.localPoly (M (a:ℚ) (b:ℚ)) v =
    BSDFiniteEuler.localPoly (Dual (a:ℚ) (b:ℚ)) v}.Finite := two_isogeny_cofinite a b
  have he v (hv : v ∉ fin.toFinset) : BSDFiniteEuler.localPoly (M (a:ℚ) (b:ℚ)) v =
      BSDFiniteEuler.localPoly (Dual (a:ℚ) (b:ℚ)) v := by simpa using hv
  ext k
  constructor
  · rintro ⟨L,hL,hk⟩
    obtain ⟨F,hF,ho⟩ := BSDFiniteEuler.transfer _ _ fin.toFinset (fun v hv ↦ (he v hv).symm) hL
    exact ⟨F,hF,(ho 1 (by norm_num)).trans hk⟩
  · rintro ⟨L,hL,hk⟩
    obtain ⟨F,hF,ho⟩ := BSDFiniteEuler.transfer _ _ fin.toFinset he hL
    exact ⟨F,hF,(ho 1 (by norm_num)).trans hk⟩

private def shift (r : ℚ) : VariableChange ℚ := ⟨1,r,0,0⟩

private theorem rational_squareclass (d : ℚ) (hd : d ≠ 0) :
    ∃ (n : ℕ) (u : ℚ), Squarefree n ∧ u ≠ 0 ∧ (d=(n:ℚ)*u^2 ∨ d= -((n:ℚ)*u^2)) := by
  have hdnum : d.num ≠ 0 := by simpa using hd
  obtain ⟨n,b,hn,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos
    (Nat.mul_pos (Int.natAbs_pos.mpr hdnum) d.den_pos)
  have hq : (d.den:ℚ) ≠ 0 := by exact_mod_cast d.den_ne_zero
  have hnum : (d.num:ℚ) = d*d.den := ((eq_div_iff hq).mp d.num_div_den.symm).symm
  have heq : (b:ℚ)^2*n = (d.num.natAbs:ℚ)*d.den := by exact_mod_cast he
  have hcast : (d.num.natAbs:ℚ) = |(d.num:ℚ)| := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hden : 0 ≤ (d.den:ℚ) := by positivity
  rw [hcast,hnum,abs_mul,abs_of_nonneg hden] at heq
  have ha : |d| = (n:ℚ)*((b:ℚ)/d.den)^2 := by
    field_simp
    linear_combination -heq
  refine ⟨n,(b:ℚ)/d.den,hs,div_ne_zero (by exact_mod_cast hb.ne') hq,?_⟩
  rcases le_total 0 d with h | h
  · exact Or.inl ((abs_of_nonneg h).symm.trans ha)
  · right
    rw [← ha,abs_of_nonpos h,neg_neg]

def short (a b : ℚ) : Affine ℚ := ⟨0,0,0,a,b⟩

private theorem coeff_of_j (a b : ℚ) [(short a b).IsElliptic] (hj : (short a b).j=287496) :
    ∃ d : ℚ, d ≠ 0 ∧ a = -11*d^2 ∧ b = 14*d^3 := by
  let E := short a b
  have hjΔ : E.c₄^3 = 287496*E.Δ := by
    change E.j=287496 at hj
    calc
      _ = E.j*E.Δ := by
        change _ = ((↑(E.Δ'⁻¹):ℚ) * E.c₄^3) * (E.Δ':ℚ)
        rw [mul_right_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = _ := by rw [hj]
  have rel : 196*a^3 + 1331*b^2 = 0 := by
    dsimp [E,short,WeierstrassCurve.c₄,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈] at hjΔ
    linear_combination hjΔ / 93312
  have ha : a ≠ 0 := by
    rintro rfl
    have hb : b=0 := by nlinarith [sq_nonneg b]
    subst b
    have discr := (short 0 0).isUnit_Δ.ne_zero
    exact discr (by norm_num [short,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈])
  have hb : b ≠ 0 := by
    rintro rfl
    have h : a^3=0 := by linarith
    exact ha (pow_eq_zero_iff (by decide : 3≠0) |>.mp h)
  refine ⟨-11*b/(14*a),div_ne_zero (mul_ne_zero (by norm_num) hb) (mul_ne_zero (by norm_num) ha),?_,?_⟩
  · field_simp
    linear_combination rel
  · field_simp
    linear_combination rel

private theorem cm_discriminant (t : ℚ) :
    (short (-11*t^2) (14*t^3)).Δ = 512*t^6 := by
  simp [short,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]; ring

theorem cm_elliptic {t : ℚ} (ht : t ≠ 0) : (short (-11*t^2) (14*t^3)).IsElliptic := by
  rw [isElliptic_iff,isUnit_iff_ne_zero,cm_discriminant]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht)

theorem cm_j (t : ℚ) [(short (-11*t^2) (14*t^3)).IsElliptic] :
    (short (-11*t^2) (14*t^3)).j = 287496 := by
  let E := short (-11*t^2) (14*t^3)
  apply mul_right_cancel₀ E.isUnit_Δ.ne_zero
  change ((↑(E.Δ'⁻¹):ℚ) * E.c₄^3) * (E.Δ':ℚ) = 287496 * E.Δ
  rw [mul_right_comm, ← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul,cm_discriminant]
  simp [E,short,WeierstrassCurve.c₄,b₂,b₄]; ring

theorem marked_short (t : ℚ) :
    shift (-2*t) • M (6*t) (t^2) = short (-11*t^2) (14*t^3) := by
  ext <;> simp [shift,short,markedEq,variableChange_a₁,variableChange_a₂,
    variableChange_a₃,variableChange_a₄,variableChange_a₆] <;> ring

private theorem signed_squareclass (d : ℚ) (hd : d≠0) :
    ∃ (n : ℕ) (t : ℤ) (u : ℚ), Squarefree n ∧ u≠0 ∧ (t:ℚ)^2=(n:ℚ)^2 ∧ d=(t:ℚ)*u^2 := by
  obtain ⟨n,u,hs,hu,he⟩ := rational_squareclass d hd
  rcases he with h | h
  · exact ⟨n,n,u,hs,hu,by norm_cast,by simpa using h⟩
  · exact ⟨n,-(n:ℤ),u,hs,hu,by push_cast; ring,by simpa using h⟩

private def scale (u : ℚ) (hu : u≠0) : VariableChange ℚ := ⟨(Units.mk0 u hu)⁻¹,0,0,0⟩

private theorem scaled_short (t u : ℚ) (hu : u≠0) : scale u hu • short (-11*t^2) (14*t^3) =
    short (-11*(t*u^2)^2) (14*(t*u^2)^3) := by
  ext <;> simp [scale,short,variableChange_a₁,variableChange_a₂,variableChange_a₃,
    variableChange_a₄,variableChange_a₆] <;> ring

private theorem signed_partner {n : ℕ} (hn : Squarefree n) (t : ℤ)
    (ht : (t:ℚ)^2=(n:ℚ)^2) : rankAndOrders (short (-11*(t:ℚ)^2) (14*(t:ℚ)^3)) = rankAndOrders (congruentCurve n) := by
  letI : NeZero n := ⟨hn.ne_zero⟩
  let a : ℤ := -3*t
  let b : ℤ := 2*t^2
  have hm : shift (-(t:ℚ)) • congruentCurve n = M (a:ℚ) (b:ℚ) := by
    ext <;> simp [shift,a,b,congruentCurve,markedEq,variableChange_a₁,variableChange_a₂,
      variableChange_a₃,variableChange_a₄,variableChange_a₆] <;> push_cast <;> rw [← ht] <;> ring
  haveI : (M (a:ℚ) (b:ℚ)).IsElliptic := hm ▸ (inferInstance : (shift (-(t:ℚ)) • congruentCurve n).IsElliptic)
  haveI := BSDMarkedPartners.dual_elliptic (a:ℚ) (b:ℚ)
  have H : rankAndOrders (M (a:ℚ) (b:ℚ)) = rankAndOrders (congruentCurve n) :=
    hm ▸ change (congruentCurve n) (shift (-(t:ℚ)))
  have H' := (integral_two_isogeny a b).trans H
  have eqn : shift (-2*(t:ℚ)) • Dual (a:ℚ) (b:ℚ) = short (-11*(t:ℚ)^2) (14*(t:ℚ)^3) := by
    ext <;> simp [shift,short,a,b,markedEq,variableChange_a₁,variableChange_a₂,
      variableChange_a₃,variableChange_a₄,variableChange_a₆] <;> ring
  exact eqn ▸ (change _ (shift (-2*(t:ℚ)))).trans H'

/-- The representative and the original curve are related by a rational coordinate change. -/
theorem marked_model_of_j (E : Affine ℚ) [E.IsElliptic] (hj : E.j = 287496) :
    ∃ (n : ℕ) (t : ℤ) (V : VariableChange ℚ), Squarefree n ∧ (t:ℚ)^2=(n:ℚ)^2 ∧
      E = V • M (6*(t:ℚ)) ((t:ℚ)^2) := by
  obtain ⟨D,a,b,h⟩ := BSDModelInvariance.exists_integralShort E
  change D • E = short (a:ℚ) (b:ℚ) at h
  haveI : (short (a:ℚ) (b:ℚ)).IsElliptic := h ▸ (inferInstance : (D • E).IsElliptic)
  have hj' : (short (a:ℚ) (b:ℚ)).j = 287496 := by
    simpa only [← h,variableChange_j] using hj
  obtain ⟨d,hd,ha,hb⟩ := coeff_of_j _ _ hj'
  obtain ⟨n,t,u,hs,hu,ht,hdu⟩ := signed_squareclass d hd
  refine ⟨n,t,D⁻¹ * (scale u hu * shift (-2*(t:ℚ))),hs,ht,?_⟩
  rw [mul_smul,mul_smul,marked_short,scaled_short,← hdu,← ha,← hb,← h,inv_smul_smul]

theorem marked_elliptic {t : ℚ} (ht : t≠0) : (M (6*t) (t^2)).IsElliptic := by
  have h := cm_elliptic ht
  rw [← marked_short] at h
  have e : (shift (-2*t))⁻¹ • (shift (-2*t) • M (6*t) (t^2)) = M (6*t) (t^2) := inv_smul_smul _ _
  exact e ▸ (inferInstance : ((shift (-2*t))⁻¹ • (shift (-2*t) • M (6*t) (t^2))).IsElliptic)

theorem marked_representative {n : ℕ} (hn : Squarefree n) (t : ℤ) (ht : (t:ℚ)^2=(n:ℚ)^2) :
    rankAndOrders (M (6*(t:ℚ)) ((t:ℚ)^2)) = rankAndOrders (congruentCurve n) := by
  have htn : (t:ℚ)≠0 := by
    intro e
    exact (pow_ne_zero 2 (by exact_mod_cast hn.ne_zero : (n:ℚ) ≠ 0)) (by simpa [e] using ht.symm)
  haveI := marked_elliptic htn
  exact (change _ (shift (-2*(t:ℚ)))).symm.trans
    ((congrArg rankAndOrders (marked_short _)).trans (signed_partner hn t ht))

theorem representative_of_j (E : Affine ℚ) [E.IsElliptic] (hj : E.j = 287496) :
    ∃ n : ℕ, Squarefree n ∧ rankAndOrders E = rankAndOrders (congruentCurve n) := by
  obtain ⟨n,t,V,hs,ht,rfl⟩ := marked_model_of_j E hj
  have htn : (t:ℚ)≠0 := by
    intro e
    exact (pow_ne_zero 2 (by exact_mod_cast hs.ne_zero : (n:ℚ) ≠ 0)) (by simpa [e] using ht.symm)
  haveI := marked_elliptic htn
  exact ⟨n,hs,(change _ V).trans (marked_representative hs t ht)⟩

theorem rank_zero_of_j (E : Affine ℚ) [E.IsElliptic] (hj : E.j = 287496) : RankZero E := by
  intro L hL h0
  obtain ⟨n,hn,he⟩ := representative_of_j E hj
  have hm : (0:WithTop ℤ) ∈ (rankAndOrders E).2 := ⟨L,hL,h0⟩
  rw [he] at hm
  obtain ⟨F,hF,ho⟩ := hm
  exact (congrArg Prod.fst he).trans (congruent hn F hF ho)

theorem weakBSD_of_j (E : Affine ℚ) [E.IsElliptic] (hj : E.j=287496) (L : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation E L) (h0 : meromorphicOrderAt L 1=0) :
    NumberField.WeakBSD E :=
  ⟨L,hL,by rw [rank_zero_of_j E hj L hL h0,h0]; rfl⟩

theorem all_ranks_iff :
    (∀ (E : Affine ℚ) [E.IsElliptic], E.j=287496 → NumberField.WeakBSD E) ↔
      (∀ n : ℕ, Squarefree n → NumberField.WeakBSD (congruentCurve n)) := by
  constructor
  · intro all n hn
    haveI := cm_elliptic (t:=(n:ℚ)) (by exact_mod_cast hn.ne_zero)
    have h := all _ (cm_j (n:ℚ))
    exact (weakBSD_iff_of_rankAndOrders (signed_partner hn (n:ℤ) (by norm_cast))).mp h
  · intro all E _ hj
    obtain ⟨n,hn,he⟩ := representative_of_j E hj
    exact (weakBSD_iff_of_rankAndOrders he).mpr (all n hn)

theorem continuation_of_j (E : Affine ℚ) [E.IsElliptic] (hj : E.j=287496) :
    ∃ (L : ℂ → ℂ) (k : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1=k := by
  obtain ⟨n,hn,he⟩ := representative_of_j E hj
  obtain ⟨F,k,_,hF,ho⟩ := OMATW.hasseWeil_congruentNumberCurve n hn
  have hk : (k:WithTop ℤ) ∈ (rankAndOrders (congruentCurve n)).2 := ⟨F,hF,ho⟩
  rw [←he] at hk
  obtain ⟨L,hL,ho'⟩ := hk
  exact ⟨L,k,hL,ho'⟩

theorem certificate_of_j (E : Affine ℚ) [E.IsElliptic] (hj : E.j=287496) :
    ∃ n : ℕ, Squarefree n ∧ ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      (BSDCentralValueAlgorithm.orderZero n = true ↔ meromorphicOrderAt L 1=0) := by
  obtain ⟨n,hn,he⟩ := representative_of_j E hj
  refine ⟨n,hn,?_⟩
  intro L hL
  have hk : meromorphicOrderAt L 1 ∈ (rankAndOrders E).2 := ⟨L,hL,rfl⟩
  rw [he] at hk
  obtain ⟨F,hF,ho⟩ := hk
  rw [←ho]
  exact BSDCentralValueAlgorithm.correct_order hn F hF

theorem congruent_j (n : ℕ) [NeZero n] : (congruentCurve n).j = 1728 := by
  let E := congruentCurve n
  apply mul_right_cancel₀ E.isUnit_Δ.ne_zero
  change ((↑(E.Δ'⁻¹):ℚ) * E.c₄^3) * (E.Δ':ℚ) = 1728 * E.Δ
  rw [mul_right_comm,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
  simp [E,congruentCurve,WeierstrassCurve.c₄,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
  ring

/-- Removing the entire j = 287496 family preserves the universal weak conjecture, at every rank. -/
theorem universal_iff_away :
    (∀ (E : Affine ℚ) [E.IsElliptic], NumberField.WeakBSD E) ↔
      (∀ (E : Affine ℚ) [E.IsElliptic], E.j ≠ 287496 → NumberField.WeakBSD E) := by
  refine ⟨fun all E _ _ ↦ all E,?_⟩
  intro away E _
  by_cases h : E.j = 287496
  · apply all_ranks_iff.mpr _ E h
    intro n hn
    haveI : NeZero n := ⟨hn.ne_zero⟩
    exact away _ (by rw [congruent_j]; norm_num)
  · exact away E h

theorem universal_iff_primitive_away :
    (∀ (E : Affine ℚ) [E.IsElliptic], NumberField.WeakBSD E) ↔
      (∀ (a b : ℤ) [(BSDModelInvariance.integralShort a b).IsElliptic],
        BSDPrimitiveModels.Primitive a b → (BSDModelInvariance.integralShort a b).j ≠ 287496 →
        NumberField.WeakBSD (BSDModelInvariance.integralShort a b)) := by
  refine ⟨fun all a b _ _ _ ↦ all _,?_⟩
  intro primitive
  apply universal_iff_away.mpr
  intro E _ hj
  obtain ⟨D,a,b,hP,hD⟩ := BSDPrimitiveModels.exists_primitiveShort E
  haveI : (BSDModelInvariance.integralShort a b).IsElliptic := hD ▸ (inferInstance : (D • E).IsElliptic)
  have hj' : (BSDModelInvariance.integralShort a b).j ≠ 287496 := by
    simpa only [←hD, variableChange_j] using hj
  exact (BSDModelInvariance.weakBSD_change E D).mp (hD.symm ▸ primitive a b hP hj')

end BSDRankZeroIsogenyClass

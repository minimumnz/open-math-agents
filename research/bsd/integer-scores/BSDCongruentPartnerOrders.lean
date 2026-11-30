import BSDRankZeroIsogenyClass

/-! Rational rank and analytic orders for four representatives in a two-isogeny class. -/
namespace BSDCongruentPartnerOrders
open WeierstrassCurve WeierstrassCurve.Affine BSDRankSampling BSDTwoIsogenyMap BSDRankZeroIsogenyClass

theorem models {n : ℕ} (hn : Squarefree n) (E : Affine ℚ)
    (hE : E=congruentCurve n ∨ E=M 0 (4*(n:ℚ)^2) ∨ E=M (-6*n) ((n:ℚ)^2) ∨
      E=M (6*n) ((n:ℚ)^2)) (D : VariableChange ℚ) :
    rankAndOrders (D • E)=rankAndOrders (congruentCurve n) := by
  classical
  have hn0 : n≠0 := by intro hz; subst n; simp at hn
  let : NeZero n := ⟨hn0⟩
  have marked (t : ℤ) (ht : (t:ℚ)^2=(n:ℚ)^2) :
      rankAndOrders (D • M (6*(t:ℚ)) ((t:ℚ)^2))=rankAndOrders (congruentCurve n) := by
    have ht0 : (t:ℚ)≠0 := by
      intro hz
      have hnq : (n:ℚ)≠0 := by exact_mod_cast hn0
      rw [hz,zero_pow (by decide)] at ht
      exact (pow_ne_zero 2 hnq) ht.symm
    let := marked_elliptic (t:=(t:ℚ)) ht0
    exact (change _ D).trans (marked_representative hn t ht)
  rcases hE with h|h|h|h <;> subst E
  · exact change _ D
  · let a : ℤ := -(n:ℤ)^2
    have he : M (0:ℚ) (a:ℚ)=congruentCurve n := by
      ext <;> norm_num [a,BSDTwoIsogenyMap.M,BSDGoodTraces.markedEq,congruentCurve]
    have : (M (0:ℚ) (a:ℚ)).IsElliptic := he ▸ (inferInstance : (congruentCurve n).IsElliptic)
    let := BSDMarkedPartners.dual_elliptic (0:ℚ) (a:ℚ)
    have hd : M 0 (4*(n:ℚ)^2)=Dual (0:ℚ) (a:ℚ) := by
      ext <;> norm_num [a,BSDTwoIsogenyMap.M,BSDTwoIsogenyMap.Dual,BSDGoodTraces.markedEq]
    rw [hd]
    exact (change _ D).trans ((integral_two_isogeny 0 a).trans (congrArg rankAndOrders he))
  · simpa using marked (-(n:ℤ)) (by push_cast; ring)
  · simpa using marked (n:ℤ) (by norm_cast)
end BSDCongruentPartnerOrders

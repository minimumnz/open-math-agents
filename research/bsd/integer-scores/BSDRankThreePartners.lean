import BSDRankThreeMellin

/-! Transfer of the higher-rank branch to the rational two-isogeny partners.
The remaining rank-one bound uses the cardinal-rank binder on the team board. -/
namespace BSDRankThreePartners
open WeierstrassCurve WeierstrassCurve.Affine BSDRankSampling BSDTwoIsogenyMap
open BSDRankZeroIsogenyClass BSDRankThreeMellin

abbrev C := congruentCurve 1254

def HigherBranch (E : Affine ℚ) : Prop :=
  ∀ (L : ℂ → ℂ) (r : ℕ), HasseWeil.HasMeromorphicContinuation E L →
    2≤r → meromorphicOrderAt L 1=r → Module.finrank ℤ E.Point=r

theorem of_same_rank_and_orders (E : Affine ℚ) (h : rankAndOrders E=rankAndOrders C) :
    Module.finrank ℤ E.Point=3 ∧
      (∀ L, HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1=1 ∨ meromorphicOrderAt L 1=3) ∧
      HigherBranch E := by
  have hr : Module.finrank ℤ E.Point=3 := (congrArg Prod.fst h).trans BSDHigherRankDescent.rank_1254
  have orders (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) :
      meromorphicOrderAt L 1=1 ∨ meromorphicOrderAt L 1=3 := by
    have hm : meromorphicOrderAt L 1∈(rankAndOrders E).2 := ⟨L,hL,rfl⟩
    rw [h] at hm
    obtain ⟨F,hF,he⟩ := hm
    rw [←he]; exact order_one_or_three F hF
  refine ⟨hr,orders,?_⟩
  intro L r hL h2 ho
  rcases orders L hL with h1|h3
  · have : r=1 := by exact_mod_cast ho.symm.trans h1
    omega
  · have : r=3 := by exact_mod_cast ho.symm.trans h3
    rw [hr,this]

theorem partner_models :
    ∀ E : Affine ℚ, (E=C ∨ E=M 0 (4*(1254:ℚ)^2) ∨ E=M (-6*1254) ((1254:ℚ)^2) ∨
      E=M (6*1254) ((1254:ℚ)^2)) →
      ∀ D : VariableChange ℚ, HigherBranch (D • E) := by
  classical
  intro E hE
  have marked (t : ℤ) (ht : (t:ℚ)^2=(1254:ℚ)^2) (D : VariableChange ℚ) :
      HigherBranch (D • M (6*(t:ℚ)) ((t:ℚ)^2)) := by
    let := marked_elliptic (t:=(t:ℚ)) (by intro hz; rw [hz] at ht; norm_num at ht)
    exact (of_same_rank_and_orders _ ((change _ D).trans (marked_representative
      (n:=1254) (by decide +kernel) t ht))).2.2
  rcases hE with h|h|h|h <;> subst E
  · intro D; exact (of_same_rank_and_orders _ (change C D)).2.2
  · let a : ℤ := -1254^2
    have he : M (0:ℚ) (a:ℚ)=C := by ext <;> norm_num [a,BSDTwoIsogenyMap.M,BSDGoodTraces.markedEq,C,congruentCurve]
    have : (M (0:ℚ) (a:ℚ)).IsElliptic := he ▸ (inferInstance : C.IsElliptic)
    let := BSDMarkedPartners.dual_elliptic (0:ℚ) (a:ℚ)
    have hd : M 0 (4*(1254:ℚ)^2)=Dual (0:ℚ) (a:ℚ) := by ext <;> norm_num [a,BSDTwoIsogenyMap.M,BSDTwoIsogenyMap.Dual,BSDGoodTraces.markedEq]
    intro D
    rw [hd]
    apply (of_same_rank_and_orders _ ?_).2.2
    exact (change _ D).trans ((integral_two_isogeny 0 a).trans (congrArg rankAndOrders he))
  · intro D
    simpa using marked (-1254) (by norm_num) D
  · intro D
    simpa using marked 1254 (by norm_num) D

theorem weakBSD_iff_rank_one_bound :
    NumberField.WeakBSD C ↔
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation C L → meromorphicOrderAt L 1=1 →
      Module.rank ℤ C.Point≤1 := by
  constructor
  · rintro ⟨F,hF,hr⟩ L hL ho
    have hh := meromorphicOrderAt_congr (hL.unique hF 1)
    rw [ho,hr,BSDHigherRankDescent.rank_1254] at hh
    norm_num at hh
  · intro h
    apply weakBSD_of_rank_one_implication
    intro L hL ho
    let : AddGroup.FG C.Point := WeierstrassCurve.Affine.fg_point_of_numberField
    let : Module.Finite ℤ C.Point := Module.Finite.iff_addGroup_fg.mpr inferInstance
    have hh := h L hL ho
    rw [← Module.finrank_eq_rank,BSDHigherRankDescent.rank_1254] at hh
    norm_num at hh

theorem weakBSD_of_board_H3 (h : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H3) :
    NumberField.WeakBSD C :=
  weakBSD_of_rank_one_implication (fun L hL ho ↦ h C L hL ho)

end BSDRankThreePartners

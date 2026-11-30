import LatticeMoments

/-! # Numerical rate needed by the four-step Green 91 reduction -/

namespace FriendlyGraph
open FriendlyGaussian Real Set

def numericalRate : Prop := StrictAnti firstPeak ∧ ∃ c : ℝ, (10:ℝ)^(-25:ℤ)<c ∧ firstPeak c=0 ∧
  ∀ γ∈Icc (c-10^(-25:ℤ)) (c+10^(-25:ℤ)), 0≤firstPeak γ → fullPeak γ=4*firstPeak γ

theorem numericalRate_of_variation
    (h : ∃ c, firstPeak c=0 ∧ (∀ η, firstPeak η=0 → η=c) ∧
      ∀ γ∈Icc (c-10^(-25:ℤ)) (c+10^(-25:ℤ)), ∃ v, VariationalConclusion γ v) : numericalRate := by
  obtain ⟨c,root,unique,var⟩ := h
  obtain ⟨c',bracket,other,_⟩ := certified_critical_parameter
  have ident := unique c' other
  subst c'
  refine ⟨firstPeak_strictAnti,c,lt_trans (by norm_num) bracket.1,root,?_⟩
  intro γ win pos
  obtain ⟨v,hv⟩ := var γ win
  exact fullPeak_eq hv pos

#print axioms numericalRate_of_variation
end FriendlyGraph

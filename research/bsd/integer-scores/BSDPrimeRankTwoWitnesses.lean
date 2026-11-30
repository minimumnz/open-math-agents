import BSDRankTwoDescent

/-! Explicit rational witnesses and matching two-isogeny descent bounds. -/
namespace BSDPrimeRankTwoWitnesses
open BSDRankSampling BSDCongruentDescent BSDQuarticDescent BSDRankTwoPoints

private def x137 (i : Fin 9) : ℚ :=
  (#[-3136/25, -38025/289, -39593/6561, -107408/38809, 469225/3136, 898857/289, 2449225/2209, 5316833/784, 5424241/38025] : Array ℚ)[i.val]!
private def y137 (i : Fin 9) : ℚ :=
  (#[77112/125, 2151240/4913, 178680880/531441, 1742138580/7645373, 129224565/175616, 851361840/4913, 3803663640/103823, 12257189295/21952, 3520013336/7414875] : Array ℚ)[i.val]!

theorem rank_137 : Module.finrank ℤ (congruentCurve 137).Point=2 := by
  have hS : CoversDual 137 (2*137).divisors := by
    refine ⟨by decide +kernel,?_⟩
    intro x y hx he
    obtain ⟨d,_,hd,_,t,_,ht⟩ := dual_x_cover 137 (by decide) hx he
    exact ⟨d,Nat.mem_divisors.mpr ⟨hd,by decide⟩,t,ht⟩
  have h := rank_bound_of_dual_classes 137 (by norm_num) hS
  rw [show ((2*137:ℕ).divisors.card)=4 by decide +kernel,show (137:ℕ).divisors.card=2 by decide +kernel] at h
  apply le_antisymm _ (rank_ge_two 137 x137 y137 (by decide +kernel))
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (by omega : 2^Module.finrank ℤ (congruentCurve 137).Point ≤ 2^2)

private def x257 (i : Fin 9) : ℚ :=
  (#[34225/49, -2779712/23409, -3236401/34225, 6016113/10816, -114383025/485809, -138109504/748225, -1345380608/119617969, -13925370497/330403329, 30741818033/5234944] : Array ℚ)[i.val]!
private def y257 (i : Fin 9) : ℚ :=
  (#[5887440/343, 8895479320/3581577, 14713603632/6331625, 13086618615/1124864, 535260279840/338608873, 1572428141544/647214625, 1126512029694480/1308261726953, 9884642126591440/6005741311233, 5384904750335895/11977551872] : Array ℚ)[i.val]!

theorem rank_257 : Module.finrank ℤ (congruentCurve 257).Point=2 := by
  have hS : CoversDual 257 (2*257).divisors := by
    refine ⟨by decide +kernel,?_⟩
    intro x y hx he
    obtain ⟨d,_,hd,_,t,_,ht⟩ := dual_x_cover 257 (by decide) hx he
    exact ⟨d,Nat.mem_divisors.mpr ⟨hd,by decide⟩,t,ht⟩
  have h := rank_bound_of_dual_classes 257 (by norm_num) hS
  rw [show ((2*257:ℕ).divisors.card)=4 by decide +kernel,show (257:ℕ).divisors.card=2 by decide +kernel] at h
  apply le_antisymm _ (rank_ge_two 257 x257 y257 (by decide +kernel))
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (by omega : 2^Module.finrank ℤ (congruentCurve 257).Point ≤ 2^2)

end BSDPrimeRankTwoWitnesses

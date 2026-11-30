import Mathlib

/-! Minkowski's bound for sextic fields containing an integral root of X³−X−1. -/
namespace BSDDiscriminant23SexticClass
open NumberField NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors
noncomputable section

theorem quotient_root {K : Type*} [Field K] [NumberField K] (t : 𝓞 K)
    (ht : t^3-t-1=0) (I : Ideal (𝓞 K)) (p : ℕ) (hp : p.Prime) (n : I.absNorm=p) :
    ∃ x : ZMod p, x^3-x-1=0 := by
  classical
  have card : Nat.card ((𝓞 K) ⧸ I)=p := n
  have : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (card ▸ hp.ne_zero)
  let : Fintype ((𝓞 K) ⧸ I) := Fintype.ofFinite _
  let e := (ZMod.ringEquivOfPrime ((𝓞 K) ⧸ I) hp (by rwa [←Nat.card_eq_fintype_card])).symm
  let m := e.toRingHom.comp (Ideal.Quotient.mk I)
  exact ⟨m t,by simpa [map_sub,map_pow] using congrArg m ht⟩

theorem principal {K : Type*} [Field K] [NumberField K] (t : 𝓞 K) (ht : t^3-t-1=0)
    (deg : Module.finrank ℚ K=6) (disc : |NumberField.discr K|≤23^3) :
    IsPrincipalIdealRing (𝓞 K) := by
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le
  intro I hb
  have hr := card_add_two_mul_card_eq_rank K
  rw [deg] at hr
  have hp : (4/Real.pi:ℝ)<32/25 := (div_lt_div_iff₀ Real.pi_pos (by norm_num)).mpr (by linarith [Real.pi_gt_d2])
  have hpow : (4/Real.pi:ℝ)^(nrComplexPlaces K) ≤ (32/25:ℝ)^3 := by
    calc
      _ ≤ (32/25:ℝ)^(nrComplexPlaces K) := pow_le_pow_left₀ (by positivity) hp.le _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hs : Real.sqrt |(NumberField.discr K:ℝ)|≤111 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    exact_mod_cast (disc.trans (by norm_num : (23:ℤ)^3 ≤111^2))
  rw [deg] at hb
  norm_num at hb
  have hn : ((I:Ideal (𝓞 K)).absNorm:ℝ)<4 := by
    refine hb.trans_lt ?_
    nlinarith [mul_le_mul hpow hs (Real.sqrt_nonneg _) (by norm_num)]
  have h4 : (I:Ideal (𝓞 K)).absNorm<4 := by exact_mod_cast hn
  have hz := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  have nc (p : ℕ) (hp : p.Prime) (h : ∀ x : ZMod p, x^3-x-1≠0) : (I:Ideal (𝓞 K)).absNorm≠p := by
    intro e; obtain ⟨x,hx⟩ := quotient_root t ht I p hp e
    exact h x hx
  have two := nc 2 (by decide) (by decide)
  have three := nc 3 (by decide) (by decide)
  rw [Ideal.absNorm_eq_one_iff.mp (show (I:Ideal (𝓞 K)).absNorm=1 by omega)]
  exact ⟨1,by simp⟩

end
end BSDDiscriminant23SexticClass

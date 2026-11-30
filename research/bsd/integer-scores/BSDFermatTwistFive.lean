import BSDFermatTwistParity

/-! The conductor-675 twist has a simple central zero. -/
namespace BSDFermatTwistFive
open BSDMordellPrior BSDFermatTwistTheta BSDFermatTwistCoefficients BSDFermatTwistParity
noncomputable section
local notation "I" => BSDMordellPrior.OMARN.leadN_I

private theorem head {n : ℕ} (hn : n<16) :
    c 5 n = if n=1 then 1 else if n=4 then -2 else if n=7 then 1 else if n=13 then -5 else 0 := by
  interval_cases n <;> norm_num [c,BSDFermatCubicCoefficients.coeff] <;> decide +kernel

theorem tail {a : ℕ → ℝ} {κ : ℝ} (hk : 0<κ) (hb : ∀ n : ℕ, |a n|≤3*n)
    {H : ℕ} (hH : 0<H) :
    -(3/κ^2*(Real.exp (-κ)^H/H)*(1-Real.exp (-κ))⁻¹) ≤
      ∑' n : ℕ, a (n+H)*I (κ*(n+H:ℕ)) := by
  have hp := (Real.exp_pos (-κ)).le
  have hu := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk)
  have hg := ((hasSum_geometric_of_lt_one hp hu).mul_left (3/κ^2*(Real.exp (-κ)^H/H))).neg
  refine hasSum_le (fun n ↦ ?_) hg ((summable_nat_add_iff H).mpr (BSDMordellPrior.OMARN.leadN_summable_I hk hb)).hasSum
  have hl := BSDMordellPrior.OMARN.leadN_abs_mul_I_le hk hb (n:=n+H) (by omega)
  have h' : 3/κ^2*(Real.exp (-κ)^(n+H)/(n+H:ℕ)) ≤ 3/κ^2*(Real.exp (-κ)^H/H)*Real.exp (-κ)^n := by
    calc _ ≤ 3/κ^2*(Real.exp (-κ)^(n+H)/H) := by gcongr; exact_mod_cast (show H≤n+H by omega)
         _ = _ := by rw [pow_add]; ring
  have hneg := neg_abs_le (a (n+H)*I (κ*(n+H:ℕ)))
  rw [abs_mul,abs_of_nonneg (BSDMordellPrior.OMARN.leadN_I_nonneg _)] at hneg
  linarith

private theorem scale_lower : 3/13 ≤ scale 5 := by
  have hR : 0<Real.sqrt 27 := by positivity
  have hs : Real.sqrt 27 ≤ 26/5 := (Real.sqrt_le_iff).mpr (by constructor <;> norm_num)
  unfold scale
  apply (le_div_iff₀ (by positivity)).mpr
  norm_num
  linarith [Real.pi_gt_three]

theorem positive : 0 < ∑' n : ℕ, (c 5 n:ℝ)*I (scale 5*n) := by
  let κ := scale 5
  let x := Real.exp (-κ)
  have hk : 0<κ := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/13) scale_lower
  have hx : 0<x := Real.exp_pos _
  have hu : x≤13/16 := by
    change Real.exp (-κ)≤_
    rw [Real.exp_neg,←one_div,div_le_iff₀ (Real.exp_pos _)]
    have h := Real.add_one_le_exp κ
    have hh : 3/13 ≤ κ := scale_lower
    linarith
  have hb (n : ℕ) : |(c 5 n:ℝ)|≤3*n := by exact_mod_cast bound 5 n
  have hs := BSDMordellPrior.OMARN.leadN_summable_I hk hb
  change 0<∑' n : ℕ, (c 5 n:ℝ)*I (κ*n)
  rw [←hs.sum_add_tsum_nat_add 16]
  have he : (∑ n ∈ Finset.range 16, (c 5 n:ℝ)*I (κ*n)) =
      I κ-2*I (κ*4)+I (κ*7)-5*I (κ*13) := by
    norm_num [Finset.sum_range_succ,head (n:=0) (by decide),head (n:=1) (by decide),
      head (n:=2) (by decide),head (n:=3) (by decide),head (n:=4) (by decide),
      head (n:=5) (by decide),head (n:=6) (by decide),head (n:=7) (by decide),
      head (n:=8) (by decide),head (n:=9) (by decide),head (n:=10) (by decide),
      head (n:=11) (by decide),head (n:=12) (by decide),head (n:=13) (by decide),
      head (n:=14) (by decide),head (n:=15) (by decide)] <;> ring
  rw [he]
  have h1 : x^3/κ ≤ I κ := BSDMordellPrior.OMARN.leadN_I_ge hk
  have h4 : I (κ*4) ≤ x^4/(κ*4)^2 := by simpa using BSDMordellPrior.OMARN.leadN_I_le hk (n:=4) (by decide)
  have h7 := BSDMordellPrior.OMARN.leadN_I_nonneg (κ*7)
  have h13 : I (κ*13) ≤ x^13/(κ*13)^2 := by simpa using BSDMordellPrior.OMARN.leadN_I_le hk (n:=13) (by decide)
  have ht := tail hk hb (H:=16) (by decide)
  change -(3/κ^2*(x^16/(16:ℕ))*(1-x)⁻¹) ≤ _ at ht
  have hn : 2*x/16 + 5*x^10/169 + 3*x^13/(16*(1-x)) < κ := by
    have hh : 3/13≤κ := scale_lower
    apply lt_of_lt_of_le _ hh
    calc 2*x/16 + 5*x^10/169 + 3*x^13/(16*(1-x)) ≤
        2*((13/16):ℝ)/16 + 5*((13/16):ℝ)^10/169 + 3*((13/16):ℝ)^13/(16*(1-13/16)) := by gcongr <;> norm_num
         _ < 3/13 := by norm_num
  have hx1 : 0<1-x := by linarith
  have est : 0<x^3/κ-2*(x^4/(κ*4)^2)-5*(x^13/(κ*13)^2)-
      3/κ^2*(x^16/16)*(1-x)⁻¹ := by
    have heq : x^3/κ-2*(x^4/(κ*4)^2)-5*(x^13/(κ*13)^2)-
        3/κ^2*(x^16/16)*(1-x)⁻¹ =
        x^3/κ^2*(κ-(2*x/16+5*x^10/169+3*x^13/(16*(1-x)))) := by
      field_simp; ring
    rw [heq]
    exact mul_pos (by positivity) (sub_pos.mpr hn)
  norm_num only [Nat.cast_ofNat] at ht
  linarith

private theorem five_away : Away 5 := OMAF36.leadF2_prime_factors (p:=5) (by decide) (by decide)

private theorem odd_inversion (t : ℝ) (ht : 0<t) :
    (∑' n : ℕ, (c 5 n:ℝ)*Real.exp (-scale 5*n/t)) =
      -(t^2*∑' n : ℕ, (c 5 n:ℝ)*Real.exp (-scale 5*n*t)) := by
  have hsign : (BSDFermatTwistTransform.sign 5:ℝ) = -1 := by norm_num [BSDFermatTwistTransform.sign]
  simpa only [hsign,neg_one_mul,neg_mul,one_mul] using inversion (d:=5) (by decide : Nat.Prime 5).squarefree five_away ht

theorem simple_zero : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    HasseWeil.HasMeromorphicContinuation (E 5) L ∧ meromorphicOrderAt L 1=1 := by
  have hs : Squarefree (5:ℕ) := (by decide : Nat.Prime 5).squarefree
  have hD : (5:ℤ)%4=1 := by decide
  exact OMAF36.leadF2_order_one_of_fe (E 5) (c 5) (coeff (D:=5) hD hs five_away) (bound 5)
    (scale 5) (scale_pos hs) odd_inversion (summable (D:=5) hD hs five_away) positive

end
end BSDFermatTwistFive

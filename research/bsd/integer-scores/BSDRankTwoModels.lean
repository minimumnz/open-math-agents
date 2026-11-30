import BSDSecondIntegral
import BSDSecondCertificate
import BSDMarkedPartners

/-! Exact weak BSD for the rank-two congruent-number curves C₄₁ and C₆₅. -/

namespace BSDRankTwoModels
noncomputable section
open BSDPrimeAbel BSDSecondMellin BSDSecondIntegral BSDSecondCertificate OMABL

theorem moment_positive {N : ℕ} (hN : N=41 ∨ N=65) : 0 < moment N := by
  let k := scale N
  let q := Real.exp (-k)
  have hN0 : 0<(N:ℝ) := by rcases hN with rfl|rfl <;> norm_num
  have hk : 0<k := by dsimp [k,scale]; positivity
  have hq : 0≤q := (Real.exp_pos _).le
  have hq' : q<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk)
  let a := leadB_tw N
  have hb := leadB_tw_bound N
  have ha0 : a 0=0 := OMACM8.cm8HE_c_zero hb
  have ha1 : a 1=1 := by
    simp [a,leadB_tw,OMATW.twCoeff,OMATW.tw4A2_baseCoeff_one,OMACM8.cmTw_one]
  obtain ⟨hs,hint⟩ := series hk hb
  have hL : Summable (loss a q) := Summable.of_nonneg_of_le (fun m ↦ by unfold loss; positivity)
    (loss_bound a hb hq) ((summable_geometric_of_lt_one hq hq').mul_left 3)
  let f (m : ℕ) := k^2*(a m*J (k*m))+loss a q m
  have hsF : Summable f := (hs.mul_left (k^2)).add hL
  have hf (m : ℕ) : 0≤f m := by
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp [f,ha0,loss]
    · have hmp : 0<(m:ℝ) := by exact_mod_cast hm
      have hj := upper (mul_pos hk hmp)
      have hpow : Real.exp (-(k*m))=q^m := by dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow] at hj
      by_cases h : 0≤a m
      · have hneg : -a m≤0 := by linarith
        simp only [f,loss,max_eq_left hneg,zero_mul,zero_div,add_zero]
        exact mul_nonneg (sq_nonneg _) (mul_nonneg h (nonneg _))
      · have hn : 0≤ -a m := by linarith
        simp only [f,loss,max_eq_right hn]
        have h1 := (le_div_iff₀ (sq_pos_of_pos (mul_pos hk hmp))).mp hj
        rw [add_comm,← neg_le_iff_add_nonneg,le_div_iff₀ (sq_pos_of_pos hmp)]
        nlinarith [mul_nonneg hn (sub_nonneg.mpr h1)]
  have hsum : f 1 ≤ ∑' m, f m := hsF.le_tsum 1 (fun m _ ↦ hf m)
  have h1 : f 1 = k^2*J k := by simp [f,loss,ha1]
  have hall : (∑' m, f m)=k^2*moment N+∑' m, loss a q m := by
    rw [show (∑' m, f m)=(∑' m : ℕ, k^2*(a m*J (k*m)))+∑' m, loss a q m from
      (hs.mul_left _).tsum_add hL,tsum_mul_left,← hint]
    rfl
  rw [h1,hall] at hsum
  have hlow := lower hk
  have hneg := negative_moment_bound hN
  change (∑' m, loss a q m)<9*k*q^21 at hneg
  change 9*q^21/k≤J k at hlow
  have hle : 9*k*q^21≤k^2*J k := by
    have H := (div_le_iff₀ hk).mp hlow
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr H)]
  exact pos_of_mul_pos_right (by linarith : 0<k^2*moment N) (sq_nonneg _)

theorem weakBSD {N : ℕ} (hN : N=41 ∨ N=65) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDRankSampling.congruentCurve N) :=
  weakBSD_of_moment hN (moment_positive hN).ne'

theorem weakBSD_C41 : WeierstrassCurve.Affine.NumberField.WeakBSD
    (⟨0,0,0,-1681,0⟩ : WeierstrassCurve.Affine ℚ) := by
  convert weakBSD (N:=41) (Or.inl rfl) using 1
  ext <;> norm_num [BSDRankSampling.congruentCurve]

theorem weakBSD_C65 : WeierstrassCurve.Affine.NumberField.WeakBSD
    (⟨0,0,0,-4225,0⟩ : WeierstrassCurve.Affine ℚ) := by
  convert weakBSD (N:=65) (Or.inr rfl) using 1
  ext <;> norm_num [BSDRankSampling.congruentCurve]

theorem rank_and_order {N : ℕ} (hN : N=41 ∨ N=65) :
    Module.finrank ℤ (BSDRankSampling.congruentCurve N).Point=2 ∧
    ∀ L, HasseWeil.HasMeromorphicContinuation (BSDRankSampling.congruentCurve N) L →
      meromorphicOrderAt L 1=2 := by
  have hr : Module.finrank ℤ (BSDRankSampling.congruentCurve N).Point=2 := by
    rcases hN with rfl|rfl
    · exact BSDRankTwoDescent.rank_41
    · exact BSDRankTwoDescent.rank_65
  obtain ⟨M,hM,hm⟩ := weakBSD hN
  refine ⟨hr,fun L hL ↦ ?_⟩
  rw [meromorphicOrderAt_congr (hL.unique hM 1),hm,hr]
  rfl

theorem partners {N : ℕ} (hN : N=41 ∨ N=65) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDTwoIsogenyMap.M 0 (4*(N:ℚ)^2)) ∧
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDTwoIsogenyMap.M (-6*(N:ℚ)) ((N:ℚ)^2)) ∧
    WeierstrassCurve.Affine.NumberField.WeakBSD (BSDTwoIsogenyMap.M (6*(N:ℚ)) ((N:ℚ)^2)) := by
  have : NeZero N := ⟨by rcases hN with rfl|rfl <;> decide⟩
  exact (BSDMarkedPartners.congruent_partners N).mp (weakBSD hN)

end
end BSDRankTwoModels

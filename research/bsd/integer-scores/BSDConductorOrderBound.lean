import BSDOuterValues
import BSDStrongStripBound
import BSDCorrectedMellinFamily

/-! A logarithmic upper bound for the Hasse–Weil central order under the
right-half-plane completion proposed in the repair of reduction R2. -/
namespace BSDConductorOrderBound
open Complex Set MeasureTheory BSDCorrectedMellinFamily
open WeierstrassCurve WeierstrassCurve.Affine BSDRankSampling
noncomputable section

def scale (C : ℕ) : ℝ := 2*Real.pi/Real.sqrt (C:ℝ)

def Matches (E : Affine ℚ) (C : ℕ) (P : WeakFEPair ℂ) : Prop :=
  ∀ s : ℂ, 3/2 < s.re → P.Λ s =
    (Complex.exp (Complex.log (C:ℂ)*(s/2))*(Complex.Gammaℂ s/2))*E.LSeries s

private theorem scale_pos {C : ℕ} (hc : 0<C) : 0<scale C := by
  unfold scale; positivity

private theorem agrees {E : Affine ℚ} {C : ℕ} {P : WeakFEPair ℂ} (hc : 0<C) (h : Matches E C P)
    {s : ℂ} (hs : 3/2<s.re) : P.Λ s=Complex.Gamma s*(scale C:ℂ)^(-s)*E.LSeries s := by
  rw [h s hs,← completion_factor hc]; rfl

theorem normalized_continuation {E : Affine ℚ} {C : ℕ} {P : WeakFEPair ℂ} (hc : 0<C)
    (hP : IsStrongFEPair P) (h : Matches E C P) :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1=meromorphicOrderAt P.Λ 1 := by
  let g (s : ℂ) := (scale C:ℂ)^s*(Complex.Gamma s)⁻¹
  have hκ := Complex.ofReal_ne_zero.mpr (scale_pos hc).ne'
  have hg : Differentiable ℂ g := (differentiable_id.const_cpow (Or.inl hκ)).mul Complex.differentiable_one_div_Gamma
  have h1 : g 1≠0 := by simpa [g] using hκ
  refine ⟨P.Λ*g,⟨fun s ↦ ((hP.differentiable_Λ.mul hg).analyticAt s).meromorphicAt,?_⟩,?_⟩
  · intro s hs
    rw [Pi.mul_apply,agrees hc h hs,Complex.cpow_neg]
    dsimp only [g]
    have hγ := Complex.Gamma_ne_zero_of_re_pos (by linarith : 0<s.re)
    field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hκ),hγ]
  · rw [meromorphicOrderAt_mul (hP.differentiable_Λ.analyticAt 1).meromorphicAt (hg.analyticAt 1).meromorphicAt,
      (hg.analyticAt 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h1,add_zero]

private theorem scale_estimates {E : Affine ℚ} {C : ℕ} {P : WeakFEPair ℂ} (hc : 0<C)
    (h : Matches E C P) :
    12 ≤ (scale C)^5*‖P.Λ 5‖ ∧
    ∀ s : ℂ, s.re=9 → ‖P.Λ s‖≤80640/(scale C)^9 := by
  have hκ := scale_pos hc
  constructor
  · rw [agrees hc h (by norm_num : (3/2:ℝ)<(5:ℂ).re),Complex.cpow_neg,Complex.cpow_ofNat,
      show Complex.Gamma 5=24 by norm_num [Complex.Gamma_ofNat_eq_factorial],
      norm_mul,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hκ,
      show ‖(24:ℂ)‖=24 by norm_num]
    have he (x : ℝ) : (scale C)^5*(24*((scale C)^5)⁻¹*x)=24*x := by field_simp [hκ.ne']
    rw [he]; linarith [BSDOuterValues.fifth E]
  · intro s hs
    rw [agrees hc h (by rw [hs]; norm_num),norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hκ,
      Complex.neg_re,hs,Real.rpow_neg hκ.le,Real.rpow_ofNat]
    calc _ ≤ (40320*((scale C)^9)⁻¹)*2 := by
               apply mul_le_mul _ (BSDOuterValues.ninth E hs) (norm_nonneg _) (by positivity)
               exact mul_le_mul_of_nonneg_right (BSDOuterValues.gamma_line hs) (by positivity)
         _ = _ := by ring

theorem completed_multiplicity {E : Affine ℚ} {C : ℕ} {P : WeakFEPair ℂ} (hc : 0<C)
    (hP : IsStrongFEPair P) (hk : P.k=2) (hg : P.g=P.f) (h : Matches E C P) :
    ∃ k : ℕ, analyticOrderAt P.Λ 1=k ∧ 2^k<6*C^2 := by
  obtain ⟨h5,h9⟩ := scale_estimates hc h
  have hκ := scale_pos hc
  have hn : P.Λ 5≠0 := by intro hz; rw [hz,norm_zero,mul_zero] at h5; norm_num at h5
  obtain ⟨k,hkord⟩ := ENat.ne_top_iff_exists.mp (OMATW.tw4ORD_analyticOrderAt_ne_top hP.differentiable_Λ hn 1)
  refine ⟨k,hkord.symm,?_⟩
  have H := BSDMellinDisk.schwarz_order hP.differentiable_Λ hkord.symm
    (BSDStrongStripBound.disk_of_right_line P hP hk hg hn h9)
  have ht := (le_div_iff₀ (pow_pos hκ 9)).mp H
  have hstep := mul_le_mul_of_nonneg_left h5 (by positivity : 0≤(2:ℝ)^k*(scale C)^4)
  have hR : (2:ℝ)^k*(scale C)^4≤6720 := by nlinarith only [ht,hstep]
  have hC : 0<(C:ℝ) := by exact_mod_cast hc
  have hsq := Real.sq_sqrt hC.le
  have hsc : (scale C)^4*(C:ℝ)^2=(2*Real.pi)^4 := by
    unfold scale
    have hh : (C:ℝ)^2=Real.sqrt (C:ℝ)^4 := by
      calc _ = (Real.sqrt (C:ℝ)^2)^2 := congrArg (fun x : ℝ ↦ x^2) hsq.symm
           _ = _ := by ring
    rw [div_pow,hh,div_mul_cancel₀ _ (pow_ne_zero _ (Real.sqrt_pos.mpr hC).ne')]
  have hconst : (1296:ℝ)<(2*Real.pi)^4 := by
    have := pow_lt_pow_left₀ (by linarith [Real.pi_gt_three] : (6:ℝ)<2*Real.pi)
      (by norm_num : (0:ℝ)≤6) (by decide : (4:ℕ)≠0)
    norm_num at this; exact this
  have h1 := mul_le_mul_of_nonneg_right hR (sq_nonneg (C:ℝ))
  rw [mul_assoc,hsc] at h1
  have h2 := mul_lt_mul_of_pos_left hconst (by positivity : 0<(2:ℝ)^k)
  have hFinal : (2:ℝ)^k<6*(C:ℝ)^2 := by nlinarith [sq_pos_of_pos hC]
  exact_mod_cast hFinal

/-- The hypotheses use the proposed repaired gluing only on Re(s) > 3/2.
The estimate holds for every meromorphic continuation of the given curve. -/
theorem conductor_bound {E : Affine ℚ} {C : ℕ} {P : WeakFEPair ℂ} (hc : 0<C)
    (hP : IsStrongFEPair P) (hk : P.k=2) (hg : P.g=P.f) (h : Matches E C P)
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) :
    ∃ k : ℕ, meromorphicOrderAt L 1=k ∧ 2^k<6*C^2 ∧ k≤2+2*Nat.clog 2 C := by
  obtain ⟨F,hF,hm⟩ := normalized_continuation hc hP h
  obtain ⟨k,ho,hb⟩ := completed_multiplicity hc hP hk hg h
  refine ⟨k,?_,hb,?_⟩
  · rw [meromorphicOrderAt_congr (hL.unique hF 1),hm,(hP.differentiable_Λ.analyticAt 1).meromorphicOrderAt_eq,ho]
    simp
  · have H : 2^k < 2^(3+2*Nat.clog 2 C) := calc
      _ < 6*C^2 := hb
      _ ≤ 8*(2^(Nat.clog 2 C))^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) C) 2)
      _ = _ := by rw [←pow_mul,show (8:ℕ)=2^3 by decide,←pow_add,Nat.mul_comm _ 2]
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp H
    omega

theorem congruent_bound {n : ℕ} (hs : Squarefree n) (L : ℂ → ℂ)
    (hL : HasseWeil.HasMeromorphicContinuation (congruentCurve n) L) :
    ∃ k : ℕ, meromorphicOrderAt L 1=k ∧ 2^k<6*(level n)^2 ∧ k≤12+4*Nat.clog 2 n := by
  obtain ⟨_,P,rfl,hc,hP,hk,hg,h,_⟩ := repaired_H1 hs
  obtain ⟨k,ho,hb,_⟩ := conductor_bound hc hP hk hg h L hL
  refine ⟨k,ho,hb,?_⟩
  have hc' : level n ≤ 32*(2^(Nat.clog 2 n))^2 := by
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) 2)
    split_ifs <;> decide
  have H : 2^k < 2^(13+4*Nat.clog 2 n) := calc
    _ < 6*(level n)^2 := hb
    _ ≤ 8*(32*(2^(Nat.clog 2 n))^2)^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hc' 2)
    _ = 8192*(2^Nat.clog 2 n)^4 := by ring
    _ = _ := by rw [pow_add,Nat.mul_comm 4 _,pow_mul]; rfl
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp H
  omega

/-- Transfer the bound to every rational model with CM invariant 287496.
The squarefree representative identifies the central order at all ranks. -/
theorem bound_of_j (E : Affine ℚ) [E.IsElliptic] (hj : E.j=287496) :
    ∃ n : ℕ, Squarefree n ∧ ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      ∃ k : ℕ, meromorphicOrderAt L 1=k ∧ 2^k<6*(level n)^2 ∧ k≤12+4*Nat.clog 2 n := by
  obtain ⟨n,hs,he⟩ := BSDRankZeroIsogenyClass.representative_of_j E hj
  refine ⟨n,hs,?_⟩
  intro L hL
  have hv : meromorphicOrderAt L 1 ∈ (BSDRankZeroIsogenyClass.rankAndOrders E).2 := ⟨L,hL,rfl⟩
  rw [he] at hv
  obtain ⟨F,hF,ho⟩ := hv
  rw [←ho]
  exact congruent_bound hs F hF

end
end BSDConductorOrderBound

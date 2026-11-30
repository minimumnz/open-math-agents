import BSDRankTwoCriterion
import BSDMellinVariation

/-! A signed Mellin kernel for the actual Hasse–Weil coefficients of every squarefree
congruent-number curve, including even parameters and either root number. -/
namespace BSDSignedMellinModel
open BSDRankSampling BSDMellinVariation WeierstrassCurve WeierstrassCurve.Affine
open Complex MeasureTheory Set
noncomputable section

def coefficient (E : Affine ℚ) (m : ℕ) : ℝ := E.LFunction m

def series (c : ℕ → ℝ) (κ t : ℝ) := ∑' m : ℕ, c m * Real.exp (-κ*m*t)

structure Model (E : Affine ℚ) (p : ℕ) where
  scale : ℝ
  scale_pos : 0 < scale
  bound (m : ℕ) : |coefficient E m| ≤ 3*m
  first : coefficient E 1=1
  inversion (t : ℝ) (ht : 0<t) :
    series (coefficient E) scale (1/t)=(-1)^p*t^2*series (coefficient E) scale t
  summable (s : ℂ) (hs : 3/2 < s.re) : LSeriesSummable ((↑) ∘ E.LFunction) s

variable {E : Affine ℚ} {p : ℕ}

def Model.kernel (M : Model E p) : Kernel p where
  theta := series (coefficient E) M.scale
  continuousOn := OMACM8.cm8HE_continuousOn_theta M.scale_pos M.bound
  rapid := OMACM8.cm8HE_theta_isBigO M.scale_pos M.bound
  inversion := M.inversion

def Model.unitFactor (M : Model E p) (s : ℂ) :=
  (M.scale:ℂ)^s*(Complex.Gamma s)⁻¹

def Model.canonical (M : Model E p) := M.kernel.completed * M.unitFactor

theorem Model.continuation (M : Model E p) : HasseWeil.HasMeromorphicContinuation E M.canonical := by
  have hc : (M.scale:ℂ)≠0 := Complex.ofReal_ne_zero.mpr M.scale_pos.ne'
  have hg : Differentiable ℂ M.unitFactor :=
    (differentiable_id.const_cpow (Or.inl hc)).mul Complex.differentiable_one_div_Gamma
  refine ⟨fun z ↦ ((M.kernel.entire.mul hg).analyticAt z).meromorphicAt,?_⟩
  intro s hs
  have he : (fun n ↦ (coefficient E n:ℂ))=(↑) ∘ E.LFunction := by funext n; simp [coefficient]
  have hh := OMACM8.cm8HE_mellin_theta_eq M.scale_pos (OMACM8.cm8HE_c_zero M.bound) M.bound
    (by linarith : 0<s.re) (he ▸ M.summable s hs)
  change M.kernel.completed s * M.unitFactor s=_
  change mellin _ s * ((M.scale:ℂ)^s * (Complex.Gamma s)⁻¹)=_
  rw [show M.kernel.theta=series (coefficient E) M.scale from rfl]
  unfold series
  rw [hh,he,Complex.cpow_neg]
  change _ = LSeries _ s
  field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hc),Complex.Gamma_ne_zero_of_re_pos (by linarith : 0<s.re)]

theorem Model.order_eq (M : Model E p) (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) :
    meromorphicOrderAt L 1=meromorphicOrderAt M.kernel.completed 1 := by
  have hc := Complex.ofReal_ne_zero.mpr M.scale_pos.ne'
  have hg : AnalyticAt ℂ M.unitFactor 1 := ((differentiable_id.const_cpow (Or.inl hc)).mul
    Complex.differentiable_one_div_Gamma).analyticAt 1
  have h1 : M.unitFactor 1≠0 := by simpa [Model.unitFactor] using hc
  rw [meromorphicOrderAt_congr (hL.unique M.continuation 1),Model.canonical,
    meromorphicOrderAt_mul (M.kernel.entire.analyticAt 1).meromorphicAt hg.meromorphicAt,
    hg.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h1,add_zero]

def parity (N : ℕ) := if N%8=5 ∨ N%8=6 ∨ N%8=7 then 1 else 0

private theorem twist_model {D : ℤ} (hD : D=1 ∨ D=4) {n : ℕ} (hn : Squarefree n) (ho : Odd n)
    {N p : ℕ} (hE : OMATW.ETw D (n:ℤ)=congruentCurve N) (κ : ℝ) (hk : 0<κ)
    (hb : ∀ m : ℕ, |(OMATW.twCoeff D n m:ℝ)|≤3*m)
    (hFE : ∀ t : ℝ, 0<t → (∑' m : ℕ, (OMATW.twCoeff D n m:ℝ)*Real.exp (-κ*m/t)) =
      (-1:ℝ)^p * (t^2 * series (fun m ↦ (OMATW.twCoeff D n m:ℝ)) κ t)) :
    ∃ M : Model (congruentCurve N) p, M.scale=κ := by
  have hd : D∈({1,-1,2,-2,4,-4,8,-8}:Finset ℤ) := by rcases hD with rfl|rfl <;> decide
  have hc (m : ℕ) : (congruentCurve N).LFunction m=OMATW.twCoeff D n m := by
    rw [←hE]; exact OMATW.LFunction_ETw D hd _ (Int.squarefree_natCast.mpr hn) (by exact_mod_cast ho) m
  have hreal : coefficient (congruentCurve N) = fun m ↦ (OMATW.twCoeff D n m:ℝ) := by
    funext m; simp [coefficient,hc]
  refine ⟨{ scale:=κ, scale_pos:=hk, bound:=by simpa only [hreal] using hb,
            first:=?_, inversion:=?_, summable:=?_ },rfl⟩
  · rw [hreal]
    rcases hD with rfl|rfl <;> simp [OMATW.twCoeff,OMATW.tw4A2_baseCoeff_one,
      OMATW.tw4A2_baseCoeff_four,OMACM8.cmTw_one,OMACM.cmCoeff_one]
  · intro t ht; rw [hreal]
    simpa only [series,mul_one_div,mul_assoc] using hFE t ht
  · intro s hs
    obtain ⟨h,_⟩ := OMATW.exists_entire_twCoeff D hd (n:ℤ) (by exact_mod_cast ho.pos.ne')
    simpa only [Function.comp_def,hc] using h s hs

theorem congruent_model {N : ℕ} (hs : Squarefree N) :
    ∃ M : Model (congruentCurve N) (parity N), M.scale=OMARN.leadN_kappa N := by
  rcases Nat.even_or_odd N with hEven|ho
  · obtain ⟨n,he⟩ := hEven
    have hnN : 2*n=N := by omega
    have hsq := hs.squarefree_of_dvd (show n∣N from ⟨2,by omega⟩)
    have h4 : ¬4∣N := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    have ho : Odd n := Nat.odd_iff.mpr (by omega)
    have hn : 0<(n:ℝ) := by exact_mod_cast ho.pos
    have hE : OMATW.ETw 4 (n:ℤ)=congruentCurve N := by
      rw [←hnN]; unfold OMATW.ETw congruentCurve; congr 1; push_cast; ring
    have heq : OMARN.leadN_kappa N=Real.pi/(4*n) := by
      simp [OMARN.leadN_kappa,←hnN]; ring
    rw [heq]
    apply twist_model (.inr rfl) hsq ho hE _ (by positivity) (BSDEvenTwistMellin.bound n)
    intro t ht
    rw [OMARN.theta_fe_even n hsq ho ht]
    unfold parity series
    split_ifs <;> norm_num <;> omega
  · have hn : 0<(N:ℝ) := by exact_mod_cast ho.pos
    have hE : OMATW.ETw 1 (N:ℤ)=congruentCurve N := by simp [OMATW.ETw,congruentCurve]
    rw [OMARN.leadN_kappa,if_pos (Nat.odd_iff.mp ho)]
    apply twist_model (.inl rfl) hs ho hE _ (by positivity) (OMABL.leadB_tw_bound N)
    intro t ht
    rw [OMARN.theta_fe_odd N hs ho ht]
    unfold parity series
    have hOdd := Nat.odd_iff.mp ho
    split_ifs <;> norm_num <;> omega

end
end BSDSignedMellinModel

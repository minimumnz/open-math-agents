import BSDRankZeroIsogenyClass
import BSDSecondMellin

/-! The log-square Mellin moment detects the next possible central order after
vanishing for odd squarefree congruent-number curves with even functional equation. -/
namespace BSDRankTwoCriterion
open BSDPrimeAbel BSDRankSampling BSDSecondMellin Complex OMABL
noncomputable section

private abbrev completed (N : ℕ) := mellin (fun t : ℝ ↦ (theta N t:ℂ))

/-- After the finite central test vanishes, the log-square integral distinguishes
order two from order at least four for every continuation of the same series. -/
theorem central_order {N : ℕ} (hs : Squarefree N) (hr : N%8=1 ∨ N%8=3)
    (hz : BSDCentralValueAlgorithm.orderZero N=false)
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation (congruentCurve N) L) :
    ∃ k : ℕ, meromorphicOrderAt L 1=k ∧ Even k ∧ 2≤k ∧
      (k=2 ↔ moment N≠0) ∧ (4≤k ↔ moment N=0) := by
  have ho : Odd N := Nat.odd_iff.mpr (by omega)
  obtain ⟨k,hk,hp⟩ := OMARN.leadN_congruentNumber_order_parity N hs L hL
  have hev : Even k := Nat.not_odd_iff_even.mp (fun h ↦ by have := hp.mp h; omega)
  have hpos : k≠0 := by
    intro he
    have htrue := (BSDCentralValueAlgorithm.correct_order hs L hL).mpr (by simpa [he] using hk)
    simp [hz] at htrue
  have htwo : 2≤k := by obtain ⟨u,hu⟩ := hev; omega
  have hn : 0<(N:ℝ) := by exact_mod_cast ho.pos
  have hκ : 0<scale N := by unfold scale; positivity
  have hb (m : ℕ) : |c N m|≤3*m := leadB_tw_bound N m
  have hC : AnalyticAt ℂ (completed N) 1 :=
    (OMACM8.cm8HE_mellin_theta_entire hκ hb (even_theta hs ho hr)).1.analyticAt 1
  let g (s : ℂ) := (scale N:ℂ)^s*(Complex.Gamma s)⁻¹
  have hg : AnalyticAt ℂ g 1 := ((differentiable_id.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr hκ.ne'))).mul Complex.differentiable_one_div_Gamma).analyticAt 1
  have hg0 : g 1≠0 := by simpa [g] using Complex.ofReal_ne_zero.mpr hκ.ne'
  have heq : canonical N=completed N*g := by funext s; simp [canonical,completed,g,mul_assoc]
  have hCanonical := (continuation_even hs ho hr).2
  have horder := (meromorphicOrderAt_congr (hCanonical.unique hL 1)).trans hk
  rw [heq,meromorphicOrderAt_mul hC.meromorphicAt hg.meromorphicAt,
    hg.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hg0,add_zero,hC.meromorphicOrderAt_eq] at horder
  have hkA : analyticOrderAt (completed N) 1=k := by
    generalize he : analyticOrderAt (completed N) 1 = e at horder ⊢
    cases e using ENat.recTopCoe with
    | top => simp at horder
    | coe n => simpa using horder
  have hsecond : iteratedDeriv 2 (completed N) 1 = ((2*moment N:ℝ):ℂ) := second hs ho hr
  have iffTwo : k=2 ↔ moment N≠0 := by
    constructor
    · intro he hz'
      have h := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hC).mp hkA |>.2
      rw [he,hsecond,hz'] at h
      simp at h
    · intro hm
      by_contra he
      have ht : (3:ℕ)≤analyticOrderAt (completed N) 1 := by
        rw [hkA]; exact_mod_cast (by omega : 3≤k)
      have hd := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hC).mp ht 2 (by decide)
      rw [hsecond] at hd
      have hv := Complex.ofReal_eq_zero.mp hd
      exact hm (by linarith)
  refine ⟨k,hk,hev,htwo,iffTwo,?_⟩
  obtain ⟨u,hu⟩ := hev
  constructor
  · intro h
    by_contra hm
    have := iffTwo.mpr hm
    omega
  · intro hm
    have hn2 : k≠2 := fun e ↦ iffTwo.mp e hm
    omega

/-- On the algebraic rank-two locus, weak BSD is equivalent to nonvanishing
of the log-square moment. No central vanishing assumption is needed. -/
theorem weakBSD_iff_of_rank_two {N : ℕ} (hs : Squarefree N) (hr : N%8=1 ∨ N%8=3)
    (hRank : Module.finrank ℤ (congruentCurve N).Point=2) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (congruentCurve N) ↔ moment N≠0 := by
  have ho : Odd N := Nat.odd_iff.mpr (by omega)
  have hL := (continuation_even hs ho hr).2
  have hz : BSDCentralValueAlgorithm.orderZero N=false := by
    cases h : BSDCentralValueAlgorithm.orderZero N with
    | false => rfl
    | true =>
      have h0 := (BSDCentralValueAlgorithm.correct_order hs _ hL).mp h
      have := BSDRankZeroIsogenyClass.congruent hs _ hL h0
      omega
  obtain ⟨k,hk,_,_,iffTwo,_⟩ := central_order hs hr hz _ hL
  constructor
  · rintro ⟨F,hF,hord⟩
    apply iffTwo.mp
    have he := meromorphicOrderAt_congr (hL.unique hF 1)
    rw [hk,hord,hRank] at he
    exact_mod_cast he
  · intro hm
    refine ⟨_,hL,?_⟩
    rw [hk,iffTwo.mpr hm,hRank]

end
end BSDRankTwoCriterion

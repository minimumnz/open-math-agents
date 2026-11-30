import BSDHigherRankDescent
import BSDConductorOrderBound
import BSDRankZeroIsogenyClass

/-! Two explicit half-line integrals for each of the two higher-rank examples. -/
namespace BSDHigherRankMoments
open WeierstrassCurve.Affine BSDRankSampling BSDSignedMellinModel BSDFirstMellinMoment
open MeasureTheory Set
noncomputable section

/-- The Fourier coefficients are those of the actual elliptic curve and the
exponential has the scale of its proven functional equation. -/
def integral (N k : ℕ) : ℝ :=
  ∫ t in Ioi (1:ℝ), series (coefficient (congruentCurve N)) (OMARN.leadN_kappa N) t * (Real.log t)^k

theorem moment_eq {N : ℕ} (M : Model (congruentCurve N) (parity N))
    (hm : M.scale=OMARN.leadN_kappa N) (i : ℕ) : moment M i=integral N (parity N+2*i) := by
  simp only [moment,BSDMellinVariation.Kernel.weight,Model.kernel,integral,hm]

theorem central_integral_zero {N : ℕ} (hs : Squarefree N) (he : parity N=0)
    (hr : 0<Module.finrank ℤ (congruentCurve N).Point) : integral N 0=0 := by
  obtain ⟨M,hm⟩ := congruent_model hs
  by_contra h
  have hn : moment M 0≠0 := by simpa [moment_eq M hm,he] using h
  have hc := (order_iff hs M _ M.continuation 0).mpr ⟨by simp,hn⟩
  have hzero : meromorphicOrderAt M.canonical 1=0 := hc.trans (by rw [he]; rfl)
  have hz := BSDRankZeroIsogenyClass.congruent hs M.canonical M.continuation hzero
  omega

/-- On an even-sign twist of positive rational rank the quadratic moment
detects exactly analytic order two. -/
theorem order_two_iff {N : ℕ} (hs : Squarefree N) (he : parity N=0)
    (hr : 0<Module.finrank ℤ (congruentCurve N).Point)
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation (congruentCurve N) L) :
    meromorphicOrderAt L 1=2 ↔ integral N 2≠0 := by
  obtain ⟨M,hm⟩ := congruent_model hs
  have h := order_iff hs M L hL 1
  simp only [he,zero_add,moment_eq M hm, Nat.reduceMul] at h
  have hz := central_integral_zero hs he hr
  refine ⟨fun ho ↦ (h.mp ho).2,fun h2 ↦ h.mpr ⟨?_,h2⟩⟩
  intro j hj
  have : j=0 := by omega
  subst j; exact hz

/-- Rank three with odd sign leaves the linear and cubic log moments. -/
theorem of_rank_three {N : ℕ} (hs : Squarefree N) (hp : parity N=1)
    (hr : Module.finrank ℤ (congruentCurve N).Point=3) :
    NumberField.WeakBSD (congruentCurve N) ↔ integral N 1=0 ∧ integral N 3≠0 := by
  obtain ⟨M,hm⟩ := congruent_model hs
  rw [BSDFirstMellinMoment.weakBSD_iff hs M]
  simp only [moment_eq M hm,hr,hp]
  constructor
  · rintro ⟨i,hi,hl,hn⟩
    have : i=1 := by omega
    subst i
    exact ⟨hl 0 (by decide),hn⟩
  · rintro ⟨h1,h3⟩
    refine ⟨1,rfl,?_,h3⟩
    intro j hj
    have : j=0 := by omega
    subst j; exact h1

/-- Rank four with even sign leaves the quadratic and quartic log moments.
The constant moment already vanishes by the rank-zero theorem. -/
theorem of_rank_four {N : ℕ} (hs : Squarefree N) (hp : parity N=0)
    (hr : Module.finrank ℤ (congruentCurve N).Point=4) :
    NumberField.WeakBSD (congruentCurve N) ↔ integral N 2=0 ∧ integral N 4≠0 := by
  have hz := central_integral_zero hs hp (by omega)
  obtain ⟨M,hm⟩ := congruent_model hs
  rw [BSDFirstMellinMoment.weakBSD_iff hs M]
  simp only [moment_eq M hm,hr,hp,zero_add]
  constructor
  · rintro ⟨i,hi,hl,hn⟩
    have : i=2 := by omega
    subst i
    exact ⟨hl 1 (by decide),hn⟩
  · rintro ⟨h2,h4⟩
    refine ⟨2,rfl,?_,h4⟩
    intro j hj
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact hz
    · exact h2

theorem at1254 : NumberField.WeakBSD (congruentCurve 1254) ↔
    integral 1254 1=0 ∧ integral 1254 3≠0 :=
  of_rank_three (by decide +kernel) (by decide) BSDHigherRankDescent.rank_1254

theorem at29274 : NumberField.WeakBSD (congruentCurve 29274) ↔
    integral 29274 2=0 ∧ integral 29274 4≠0 :=
  of_rank_four (by decide +kernel) (by decide) BSDHigherRankDescent.rank_29274

/-- For the rank-four example every continuation has an even central zero of
order at least two. The upper limit follows from the explicit conductor bound. -/
theorem order_29274 (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation (congruentCurve 29274) L) :
    ∃ k : ℕ, meromorphicOrderAt L 1=k ∧ Even k ∧ 2≤k ∧ k≤68 := by
  have hs : Squarefree 29274 := by decide +kernel
  obtain ⟨k,hk,hpow,_⟩ := BSDConductorOrderBound.congruent_bound hs L hL
  obtain ⟨i,hi⟩ := order_index hs L hL
  have he : k=parity 29274+2*i := by exact_mod_cast hk.symm.trans hi
  rw [show parity 29274=0 by decide,zero_add] at he
  have hn : k≠0 := by
    intro h
    have hh := BSDRankZeroIsogenyClass.congruent hs L hL (by simpa [h] using hk)
    rw [BSDHigherRankDescent.rank_29274] at hh; contradiction
  have hmax : k<70 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (hpow.trans (by decide : 6*(BSDCorrectedMellinFamily.level 29274)^2 < 2^70))
  exact ⟨k,hk,⟨i,by omega⟩,by omega,by omega⟩

theorem order_1254 (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation (congruentCurve 1254) L) :
    ∃ k : ℕ, meromorphicOrderAt L 1=k ∧ Odd k ∧ k≤51 := by
  have hs : Squarefree 1254 := by decide +kernel
  obtain ⟨k,hk,hpow,_⟩ := BSDConductorOrderBound.congruent_bound hs L hL
  obtain ⟨i,hi⟩ := order_index hs L hL
  have he : k=parity 1254+2*i := by exact_mod_cast hk.symm.trans hi
  rw [show parity 1254=1 by decide] at he
  have hmax : k<52 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (hpow.trans (by decide : 6*(BSDCorrectedMellinFamily.level 1254)^2 < 2^52))
  exact ⟨k,hk,⟨i,by omega⟩,by omega⟩

end
end BSDHigherRankMoments
